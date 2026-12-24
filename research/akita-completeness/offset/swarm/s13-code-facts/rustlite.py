"""A small Rust reader for code_facts2.py: comment and string blanking, #[cfg(test)] removal, fn items, call sites.

It is not a Rust parser. It keeps every character position and line number of the input, so a site found in the
blanked text is a site in the source. Limits are listed in the docstring of code_facts2.py.
"""
import re

IDENT = r"[A-Za-z_][A-Za-z0-9_]*"


def blank(text, keep_strings=False):
    """Replace comments (and string and char literal contents unless keep_strings) by spaces, keeping newlines."""
    out, i, n = [], 0, len(text)

    def spaces(chunk):
        return "".join(c if c == "\n" else " " for c in chunk)

    while i < n:
        c = text[i]
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(spaces(text[i:j]))
            i = j
        elif text.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append(spaces(text[i:j]))
            i = j
        elif c == "r" and re.match(r'r#*"', text[i:i + 12]) and (i == 0 or not re.match(r"[A-Za-z0-9_]", text[i - 1])):
            hashes = len(re.match(r"r(#*)", text[i:]).group(1))
            close = '"' + "#" * hashes
            j = text.find(close, i + 2 + hashes)
            j = n if j < 0 else j + len(close)
            body = text[i:j]
            out.append(body if keep_strings else body[:2 + hashes] + spaces(body[2 + hashes:-len(close)]) + close)
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            body = text[i:j + 1]
            out.append(body if keep_strings else '"' + spaces(body[1:-1]) + '"')
            i = j + 1
        elif c == "'":
            m = re.match(r"'(\\x[0-9a-fA-F]{2}|\\u\{[0-9a-fA-F]+\}|\\.|[^\\'\n])'", text[i:i + 14])
            if m:
                out.append(m.group(0) if keep_strings else "'" + " " * (len(m.group(0)) - 2) + "'")
                i += len(m.group(0))
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def match_brace(text, open_index):
    depth = 0
    for j in range(open_index, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return j
    raise ValueError(f"unbalanced brace at offset {open_index}")


ITEM_KEYWORD = re.compile(r"(pub\b(\s*\([^)]*\))?|fn|mod|impl|use|struct|enum|union|const|static|type|trait|unsafe|async|extern|"
                          r"macro_rules)\b")


def item_end(text, k):
    """End (exclusive) of the item, field, arm or statement that an attribute ending at offset k applies to."""
    while True:
        m = re.match(r"\s*#\[", text[k:])
        if not m:
            break
        depth, j = 0, k + m.end() - 1
        while True:
            depth += text[j] == "["
            depth -= text[j] == "]"
            j += 1
            if depth == 0:
                break
        k = j
    is_item = ITEM_KEYWORD.match(text[k:].lstrip()) is not None
    depth = 0
    for j in range(k, len(text)):
        ch = text[j]
        if ch in "([":
            depth += 1
        elif ch in ")]":
            if depth == 0:
                return j
            depth -= 1
        elif ch == ";" and depth == 0:
            return j + 1
        elif ch == "," and depth == 0 and not is_item:
            return j + 1
        elif ch == "}" and depth == 0:
            return j
        elif ch == "{" and depth == 0:
            end = match_brace(text, j) + 1
            if is_item:
                return end
            rest = re.match(r"\s*,", text[end:])
            return end + (rest.end() if rest else 0)
    raise ValueError(f"no item end after offset {k}")


CFG_TEST = re.compile(r"#\[cfg\(\s*(test|all\(\s*test\b[^\]]*|any\(\s*test\b[^\]]*)\s*\)\]")


def drop_tests(blanked):
    """Blank every item under #[cfg(test)], #[cfg(all(test, ..))], #[cfg(any(test, ..))] and every #[test] fn."""
    chars = list(blanked)
    for m in list(CFG_TEST.finditer(blanked)) + list(re.finditer(r"#\[test\]", blanked)):
        end = item_end(blanked, m.end())
        for idx in range(m.start(), end):
            if chars[idx] != "\n":
                chars[idx] = " "
    return "".join(chars)


def code(text):
    return drop_tests(blank(text))


def line_of(text, offset):
    return text.count("\n", 0, offset) + 1


class Fn:
    def __init__(self, name, start, body_start, end, text):
        self.name, self.start, self.body_start, self.end = name, start, body_start, end
        self.line = line_of(text, start)
        self.end_line = line_of(text, end)
        self.body = text[body_start:end] if body_start is not None else ""
        self.signature = text[start:body_start if body_start is not None else end]


def fns(text):
    """Every `fn` item of already blanked text, with its brace-matched body (None body for a declaration)."""
    out = []
    for m in re.finditer(r"\bfn\s+(" + IDENT + r")", text):
        depth, body_start, end = 0, None, None
        for j in range(m.end(), len(text)):
            ch = text[j]
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == ";" and depth == 0:
                end = j + 1
                break
            elif ch == "{" and depth == 0:
                body_start, end = j, match_brace(text, j) + 1
                break
        if end is None:
            raise ValueError(f"fn {m.group(1)} has no end")
        out.append(Fn(m.group(1), m.start(), body_start, end, text))
    return out


def fn_named(text, name, nth=0):
    found = [f for f in fns(text) if f.name == name and f.body_start is not None]
    if len(found) <= nth:
        raise LookupError(f"fn {name} #{nth} not found")
    return found[nth]


def enclosing_fn(fn_list, offset):
    best = None
    for f in fn_list:
        if f.body_start is not None and f.body_start <= offset < f.end:
            if best is None or f.start > best.start:
                best = f
    return best


def calls(text, names):
    """Offsets and names of call sites `name(`, `name::<..>(` of the given names, excluding `fn name` definitions."""
    pattern = re.compile(r"(?<![A-Za-z0-9_])(" + "|".join(sorted(map(re.escape, names), key=len, reverse=True))
                         + r")\s*(::\s*<[^;{}()]*?>)?\s*\(")
    out = []
    for m in pattern.finditer(text):
        if re.search(r"\bfn\s+$", text[max(0, m.start() - 8):m.start()]):
            continue
        out.append((m.start(), m.group(1)))
    return out


def squash(text):
    return re.sub(r"\s+", " ", text).strip()
