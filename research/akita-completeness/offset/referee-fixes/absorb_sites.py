#!/usr/bin/env python3
"""Independent enumeration of transcript absorb call sites in the pristine Akita sources.

Usage: python3 -I absorb_sites.py > absorb_sites.log

Differs from fixes-final/code_facts.py part 1 in three ways, to catch what its line regex could miss:
  - test code is removed by brace-matching every item under #[cfg(test)] (not by stopping at the first `mod tests`);
  - calls are found on the comment-stripped whole file, so a name and its `(` may sit on different lines;
  - the name list is wider (send, absorb, *_messages, exchange, send_* helpers, grind variants).
It prints every site that code_facts.py does not list, and every caller of the public helpers.
"""
import re
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
AKITA = Path.home() / ".cargo/git/checkouts/akita-deccb47facf8d8da/999b59f"
CODE_FACTS = Path(__file__).resolve().parent.parent / "fixes-final" / "code_facts.py"


def strip_comments(text):
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append("".join(c if c == "\n" else " " for c in text[i:j]))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('"' + "".join(c if c == "\n" else " " for c in text[i + 1:j]) + '"')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def remove_cfg_test(text):
    chars = list(text)
    for m in re.finditer(r"#\[cfg\((test|all\(test[^\]]*|any\(test[^\]]*)\)\]", text):
        start = m.start()
        k = m.end()
        semi = text.find(";", k)
        brace = text.find("{", k)
        if brace < 0 or (0 <= semi < brace):
            end = semi + 1
        else:
            depth, j = 0, brace
            while j < len(text):
                if text[j] == "{":
                    depth += 1
                elif text[j] == "}":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            end = j + 1
        for idx in range(start, min(end, len(chars))):
            if chars[idx] != "\n":
                chars[idx] = " "
    return "".join(chars)


NAMES = (r"public_bytes|public_fields|public_extensions|public|public_message|public_message_as|public_message_with|"
         r"public_messages|prover_message|prover_message_with|prover_message_as|prover_messages|bind_instance|grind|"
         r"public_grind|send|absorb|send_nonce|send_field_group|send_byte_group|send_bounded_bytes|send_field_digest|"
         r"exchange|exchange_extension_group|send_padded|send_atoms|bind_outer_statement")
CALL = re.compile(r"(?<![A-Za-z0-9_])(" + NAMES + r")\s*(::\s*<[^;{}()]*?>)?\s*\(")
DEF = re.compile(r"\bfn\s+$")


def main():
    head = subprocess.run(["git", "-C", str(AKITA), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    print(f"akita checkout HEAD {head}")
    listed = set(re.findall(r'"(akita-[a-z-]+/src/[^"]+\.rs:\d+)"', CODE_FACTS.read_text()))
    found = {}
    crates = AKITA / "crates"
    for path in sorted(crates.glob("*/src/**/*.rs")):
        rel = str(path.relative_to(crates))
        if "/tests/" in rel or rel.endswith("tests.rs") or "/benches/" in rel:
            continue
        raw = path.read_text()
        text = remove_cfg_test(strip_comments(raw))
        for m in CALL.finditer(text):
            before = text[max(0, m.start() - 4):m.start()]
            if before.endswith("fn "):
                continue
            line = text.count("\n", 0, m.start()) + 1
            found.setdefault(f"{rel}:{line}", m.group(1))
    by_name = {}
    for site, name in found.items():
        by_name.setdefault(name, []).append(site)
    for name in sorted(by_name):
        sites = sorted(by_name[name])
        print(f"\n{name}: {len(sites)} call sites")
        for s in sites:
            mark = "listed" if s in listed else ""
            print(f"   {s} {mark}")
    primitive = {"public", "public_message", "public_message_as", "public_message_with", "public_messages",
                 "prover_message", "prover_message_with", "prover_message_as", "prover_messages", "bind_instance",
                 "grind", "public_grind", "send", "absorb", "public_bytes", "public_fields", "public_extensions"}
    unlisted = sorted(s for s, n in found.items() if n in primitive and s not in listed
                      and not s.startswith("akita-verifier/"))
    print(f"\nprimitive or public-helper call sites outside akita-verifier that code_facts.py does not list: {len(unlisted)}")
    for s in unlisted:
        print(f"   {s} {found[s]}")


if __name__ == "__main__":
    main()
