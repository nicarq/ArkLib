#!/usr/bin/env python3
"""Code facts behind completeness-final.md, each one extracted and each one able to fail.

Usage: python3 -I code_facts2.py > code_facts2.log      (exit 0 when every fact holds and every mutation is caught)

Replaces fixes-final/code_facts.py, whose citation checks tested that a substring occurs in a line range.

Every fact here has four parts:
  extract   a function that computes a value from an input: the pristine source parsed by rustlite.py, or the
            output of a run of pristine code (runs/), or the archived patch and planner reruns;
  proof     the value the proof uses, parsed from completeness-final.md where the proof prints it;
  relation  `eq` (real == proof) or `le` (real <= proof, for an upper bound);
  mutation  a deliberately altered copy of the input. The fact passes only if the real input satisfies the relation
            AND the same extractor on the altered input does not. A mutation that leaves the input unchanged is
            an error.

Inputs, read only:
  Akita        `git archive HEAD` of /tmp/akita-w2/akita at 999b59f0 (the working tree there is patched; HEAD is not)
  jolt         `git show HEAD:` in ~/.cargo/git/checkouts/jolt-bc4943ecdf5f6930/25d87ba
  spongefish   ~/.cargo/registry/src/.../spongefish-0.8.0, checked against the .crate file and Cargo.lock's checksum
  runs/        plan_dump_pristine.log, events_all_pristine_nv30.log, events_all_probe_nv30.log, made in the
               worktree /tmp/akita-swarm/s13-code-facts (HEAD 999b59f0, no planner patch) with the examples
               referee-fixes/k5_plan_dump.rs and k5_events.rs (all events printed), the last after instrument.py
  offset/      completeness-final.md, pricing/planner-probe.patch, fixes-final/planner-rerun/, the plan TSVs,
               referee-fixes/k5_plan_dump.log (made in the patched tree)

Labels: [read] parsed from source; [run] parsed from the output of a run; [exact] integer arithmetic on extracted values.

Limits, none of which a fact below hides:
  - rustlite.py matches names, not types, and treats all cfg(feature) code as live. It can over-count (A2 classifies
    the Vec::append hits). It would miss an absorb reached through an API outside the five external files of A1, a
    macro-generated name or an `.into()` construction. A20 rules out renamed imports and function values.
  - R9's table of which site runs once per fold level is typed here; R10 checks it per family and level on one run.
  - The runs use the published fp32_dense 30-variable row, not C1 (which differs in the L5 cap only, P6), and the
    logged prove has no rejected fold attempt, so a discarded preview is covered by A15, A16 and K4a to K4d only.
  - That batching_coeff is gamma and binary_batching is zeta_bin is read from the names.
  - E0's d := H_dig(T_DIG), one digest step per absorb, and P_256's 256 root phases are specification, not code.
  - P3 parses the patch's switch defaults; neutrality of the other hunks is shown by run on one row (P5, P7, P8).
"""
import hashlib
import io
import re
import subprocess
import sys
import tarfile
from decimal import Decimal, getcontext
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent.parent / "s13-code-facts"
sys.path.insert(0, str(HERE))
import rustlite as R  # noqa: E402

OFF = HERE.parent.parent
RUNS = HERE / "runs"
HOME = Path.home()
AKITA = Path("/tmp/akita-w2/akita")
JOLT = HOME / ".cargo/git/checkouts/jolt-bc4943ecdf5f6930/25d87ba"
JOLT_SRC = "crates/jolt-transcript/src/"
REGISTRY = HOME / ".cargo/registry"
SPONGEFISH = REGISTRY / "src/index.crates.io-1949cf8c6b5b557f/spongefish-0.8.0"
SPONGEFISH_CRATE = REGISTRY / "cache/index.crates.io-1949cf8c6b5b557f/spongefish-0.8.0.crate"
AKITA_REV = "999b59f0b4ba5caa8790d48cb2fd8d14a5e99719"

FAILS, DIFFS, COUNT = [], [], [0, 0]
# Where the `proof` value of a fact comes from.
#   md    parsed from completeness-final.md by a regular expression on the sentence that states it
#   list  parsed from an artifact the proof cites (the site list of fixes-final/code_facts.py, final_checks.log)
#   pin   written in this file after reading the code and the proof's prose side by side: the check then shows that
#         the code has exactly this structure, and the fact's claim text names the proof statement it stands for
ORIGIN = {"A4": "list", "A8": "list", "A9": "list", "A13": "md", "A16": "md", "A17": "md", "R4": "md", "R6": "md",
          "R7": "md", "R9": "md", "R12": "md", "R13": "md", "K5a": "md", "K5b": "md", "K5d": "md", "D1": "list"}


# ---------------------------------------------------------------------------------------------------------------
# The fact harness
# ---------------------------------------------------------------------------------------------------------------

def show(value, limit=600):
    if isinstance(value, (set, frozenset)):
        value = sorted(value)
    text = repr(value)
    return text if len(text) <= limit else text[:limit] + f"... ({len(text)} chars)"


def holds(relation, real, proof):
    if relation == "eq":
        return real == proof
    if relation == "le":
        return real <= proof
    raise ValueError(relation)


def run_extract(extract, source):
    try:
        return extract(source), None
    except Exception as error:  # a broken input must fail the fact, not the script
        return None, f"{type(error).__name__}: {error}"


def fact(fid, label, claim, proof, extract, source, mutations, relation="eq"):
    """One falsifiable fact. `mutations` is a list of (description, function source -> altered source)."""
    COUNT[0] += 1
    real, error = run_extract(extract, source)
    ok = error is None and holds(relation, real, proof)
    lines = [f"     real  {show(real) if error is None else 'EXTRACTION FAILED ' + error}",
             f"     proof {show(proof)}   relation real {'==' if relation == 'eq' else '<='} proof"]
    if error is None and not ok and isinstance(real, (set, frozenset, dict)) and isinstance(proof, type(real)):
        keys_real, keys_proof = set(real), set(proof)
        lines.append(f"     only in real  {show(keys_real - keys_proof)}")
        lines.append(f"     only in proof {show(keys_proof - keys_real)}")
        if isinstance(real, dict):
            lines.append(f"     differing     {show({k: (real[k], proof[k]) for k in keys_real & keys_proof if real[k] != proof[k]})}")
    caught = bool(mutations)
    for description, mutate in mutations:
        COUNT[1] += 1
        try:
            altered = mutate(source)
        except Exception as mutation_error:
            lines.append(f"     mutation `{description}` COULD NOT BE APPLIED: {mutation_error}")
            caught = False
            continue
        if altered == source:
            lines.append(f"     mutation `{description}` LEFT THE INPUT UNCHANGED")
            caught = False
            continue
        m_real, m_error = run_extract(extract, altered)
        m_ok = m_error is None and holds(relation, m_real, proof)
        got = f"extraction fails ({m_error})" if m_error else f"real {show(m_real, 160)}"
        lines.append(f"     mutation `{description}`: {got} -> {'NOT CAUGHT' if m_ok else 'caught'}")
        caught = caught and not m_ok
    status = "PASS" if ok and caught else "FAIL"
    print(f"{status} {fid} [{label}] [proof value: {ORIGIN.get(fid, 'pin')}] {claim}")
    print("\n".join(lines))
    if not ok:
        DIFFS.append(f"{fid}: real {show(real, 300) if error is None else error} vs proof {show(proof, 300)}")
    if status == "FAIL":
        FAILS.append(fid)
    return real


def replace_once(text, old, new):
    if text.count(old) < 1:
        raise ValueError(f"mutation anchor {old!r} not found")
    return text.replace(old, new, 1)


def text_mut(description, old, new):
    return description, lambda text: replace_once(text, old, new)


# ---------------------------------------------------------------------------------------------------------------
# Inputs
# ---------------------------------------------------------------------------------------------------------------

def git(path, *args, binary=False):
    out = subprocess.run(["git", "-C", str(path), *args], capture_output=True, check=True)
    return out.stdout if binary else out.stdout.decode()


def akita_tree():
    """Every tracked file under crates/ at HEAD, as {path: text}, plus Cargo.lock."""
    archive = tarfile.open(fileobj=io.BytesIO(git(AKITA, "archive", "HEAD", "crates", "Cargo.lock", binary=True)))
    tree = {}
    for member in archive.getmembers():
        if member.isfile() and (member.name.endswith(".rs") or member.name.endswith(".toml") or member.name == "Cargo.lock"):
            tree[member.name] = archive.extractfile(member).read().decode()
    return tree


def production(rel):
    parts = rel.split("/")
    return (rel.endswith(".rs") and len(parts) > 3 and parts[0] == "crates" and parts[2] == "src"
            and "/tests/" not in rel and not rel.endswith("tests.rs") and "/benches/" not in rel)


CODE_CACHE = {}


def code(text):
    cached = CODE_CACHE.get(text)
    if cached is None:
        cached = CODE_CACHE[text] = R.code(text)
    return cached


FN_CACHE = {}


def fns_of(blanked):
    cached = FN_CACHE.get(blanked)
    if cached is None:
        cached = FN_CACHE[blanked] = R.fns(blanked)
    return cached


def key_of(rel, line):
    return f"{rel[len('crates/'):]}:{line}"


def call_sites(tree, names, where=production, loops=False):
    """{crate/src/file.rs:line: (called name, enclosing fn)} over the production sources of the tree.

    A second call on one line gets the key `file.rs:line#2`. With loops=True the value also carries the headers of
    the loops of the enclosing function that contain the call.
    """
    out = {}
    for rel in sorted(tree):
        if not where(rel):
            continue
        blanked = code(tree[rel])
        for offset, name in R.calls(blanked, names):
            enclosing = R.enclosing_fn(fns_of(blanked), offset)
            key, ordinal = key_of(rel, R.line_of(blanked, offset)), 1
            while (key if ordinal == 1 else f"{key}#{ordinal}") in out:
                ordinal += 1
            key = key if ordinal == 1 else f"{key}#{ordinal}"
            value = (name, enclosing.name if enclosing else None)
            if loops:
                value += (enclosing_loops(enclosing.body, offset - enclosing.body_start) if enclosing else [],)
            out[key] = value
    return out


def tree_edit(rel, old, new):
    def mutate(tree):
        altered = dict(tree)
        altered[rel] = replace_once(tree[rel], old, new)
        return altered
    return mutate


def tree_append(rel, extra):
    def mutate(tree):
        altered = dict(tree)
        altered[rel] = tree[rel] + extra
        return altered
    return mutate


def fn_body(text, name, nth=0):
    return R.fn_named(code(text), name, nth).body


def ordered(body, patterns):
    """Names of the patterns in the order their matches occur in body (every match)."""
    hits = []
    for name, pattern in patterns.items():
        hits += [(m.start(), name) for m in re.finditer(pattern, body)]
    return [name for _, name in sorted(hits)]


def call_args(text, open_paren):
    """Top-level comma-separated arguments of the call whose `(` is at open_paren, squashed.

    A closure's parameter list `|a, b|` at the start of an argument is not split.
    """
    depth, start, args, j = 0, open_paren + 1, [], open_paren
    while j < len(text):
        ch = text[j]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
            if depth == 0:
                last = R.squash(text[start:j])
                return args + ([last] if last else [])
        elif ch == "," and depth == 1:
            args.append(R.squash(text[start:j]))
            start = j + 1
        elif ch == "|" and depth == 1 and text[start:j].strip() in ("", "move"):
            j = text.index("|", j + 1)
        j += 1
    raise ValueError("unbalanced call")


def args_of(body, pattern):
    match = re.search(pattern, body)
    if not match:
        raise LookupError(f"no call matching {pattern}")
    return call_args(body, body.index("(", match.end() - 1))


def top_level_terms(expression):
    """Split an expression on `+` at bracket depth 0."""
    depth, start, terms = 0, 0, []
    for j, ch in enumerate(expression):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "+" and depth == 0:
            terms.append(R.squash(expression[start:j]))
            start = j + 1
    return terms + [R.squash(expression[start:])]


def enclosing_loops(body, offset):
    """Squashed headers of the for/while/loop blocks of body that contain offset, outermost first."""
    out = []
    for m in re.finditer(r"\b(for|while|loop)\b", body):
        if m.start() >= offset:
            break
        depth, brace = 0, None
        for j in range(m.end(), len(body)):
            ch = body[j]
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == "{" and depth == 0:
                brace = j
                break
            elif ch == ";" and depth == 0:
                break
        if brace is not None and brace < offset < R.match_brace(body, brace):
            out.append(R.squash(body[m.start():brace]))
    return out


def enclosing_call(body, offset):
    """Name of the innermost call whose argument list contains offset, or None."""
    depth = 0
    for j in range(offset - 1, -1, -1):
        ch = body[j]
        if ch == ")":
            depth += 1
        elif ch == "(":
            if depth == 0:
                m = re.search(r"(" + R.IDENT + r")\s*(::\s*<[^()]*>)?\s*$", body[:j])
                return m.group(1) if m else None
            depth -= 1
    return None


def proof_number(md, pattern, group=1):
    match = re.search(pattern, md)
    if not match:
        raise LookupError(f"completeness-final.md has no text matching {pattern!r}")
    return int(match.group(group).replace(",", ""))


def plan_runs(log):
    """Rows of the plan dump: (index, site, kind, multiplicity, grind_bits, nonce_bits)."""
    rows = []
    for line in log.splitlines():
        m = re.fullmatch(r"(\d+)\t(.+?)\tkind=(\w+)\tmult=(\d+)\tgrind_bits=(\d+)\tnonce_bits=(\d+)\tloss=(\d+)", line)
        if m:
            rows.append((int(m.group(1)), m.group(2), m.group(3), int(m.group(4)), int(m.group(5)), int(m.group(6))))
    if [row[0] for row in rows] != list(range(len(rows))):
        raise ValueError("plan dump rows are not numbered 0..n-1")
    return rows


def plan_scalar(log, name):
    m = re.search(r"(?m)(?:^|\s)" + re.escape(name) + r"=(\S+)", log)
    if not m:
        raise LookupError(f"plan dump has no {name}")
    return m.group(1)


def events(log, role):
    """Transcript events of one role: dicts with index, kind and the integer fields."""
    rows = []
    for line in log.splitlines():
        if not line.startswith(f"[{role}] ") or "\t" not in line:
            continue
        parts = line[len(role) + 3:].split("\t")
        row = {"index": int(parts[0]), "kind": parts[1]}
        for item in parts[2:]:
            name, value = item.split("=")
            row[name] = int(value)
        rows.append(row)
    if [row["index"] for row in rows] != list(range(len(rows))):
        raise ValueError(f"{role} events are not numbered 0..n-1")
    return rows


def log_scalar(log, name):
    m = re.search(r"(?m)^" + re.escape(name) + r"=(\S+)", log) or re.search(r"\b" + re.escape(name) + r"=(\S+)", log)
    if not m:
        raise LookupError(f"log has no {name}")
    return m.group(1)


def probe(log):
    return {m.group(1): int(m.group(2)) for m in re.finditer(r"(?m)^absorb_probe\t(\w+)\t(\d+)$", log)}


def tsv_rows(text):
    rows, scalars = {}, {}
    for line in text.splitlines():
        parts = line.split("\t")
        if parts[0] in ("L0", "L1", "L2", "L3", "L4", "L5", "T"):
            rows[parts[0]] = dict(p.split("=", 1) for p in parts[1:] if "=" in p)
        elif len(parts) == 2:
            scalars[parts[0]] = parts[1]
    return rows, scalars


def schedule_lines(text):
    return [line for line in text.splitlines() if re.match(r"(L[0-5]|T)\t", line)]


# ---------------------------------------------------------------------------------------------------------------
# Part 0. The inputs are the cited revisions
# ---------------------------------------------------------------------------------------------------------------

def part0(tree):
    print("## 0. Inputs")
    fact("S1", "read", "the Akita sources parsed below are HEAD of /tmp/akita-w2/akita, revision 999b59f0",
         AKITA_REV, lambda out: out.strip(), git(AKITA, "rev-parse", "HEAD"),
         [text_mut("another revision", "999b59f0", "999b59f1")])

    def jolt_pin(lock):
        m = re.search(r'name = "jolt-transcript"\nversion = "[^"]+"\nsource = "git\+[^"?]+\?rev=([0-9a-f]+)#([0-9a-f]+)"', lock)
        return (m.group(1), m.group(2))
    jolt_head = git(JOLT, "rev-parse", "HEAD").strip()
    fact("S2", "read", "Akita's Cargo.lock pins jolt-transcript at the revision of the jolt checkout read below",
         (jolt_head, jolt_head), jolt_pin, tree["Cargo.lock"],
         [("lock names another jolt-transcript revision", lambda lock: re.sub(
             r'(name = "jolt-transcript"\nversion = "[^"]+"\nsource = "git\+[^"?]+\?rev=)2', r"\g<1>3", lock))])
    fact("S3", "read", "the jolt checkout has no local change under crates/jolt-transcript",
         "", lambda out: out.strip(), git(JOLT, "status", "--porcelain", "--", "crates/jolt-transcript"),
         [("a modified file", lambda out: out + " M crates/jolt-transcript/src/prover.rs\n")])

    def spongefish_pin(lock):
        m = re.search(r'name = "spongefish"\nversion = "([^"]+)"\nsource = "registry[^"]*"\nchecksum = "([0-9a-f]+)"', lock)
        return (m.group(1), m.group(2))
    crate_bytes = SPONGEFISH_CRATE.read_bytes()
    fact("S4", "read", "Akita's Cargo.lock pins spongefish 0.8.0 with the SHA-256 of the local .crate file",
         ("0.8.0", hashlib.sha256(crate_bytes).hexdigest()), spongefish_pin, tree["Cargo.lock"],
         [text_mut("lock carries another checksum", 'checksum = "62560b50', 'checksum = "72560b50')])

    def unpacked_equals_crate(src_files):
        archive = tarfile.open(fileobj=io.BytesIO(crate_bytes), mode="r:gz")
        packed = {m.name.split("/", 1)[1]: archive.extractfile(m).read() for m in archive.getmembers()
                  if m.isfile() and "/src/" in m.name and m.name.endswith(".rs")}
        return sorted(name for name in set(packed) | set(src_files) if packed.get(name) != src_files.get(name))
    spongefish_files = {str(p.relative_to(SPONGEFISH)): p.read_bytes() for p in sorted(SPONGEFISH.glob("src/**/*.rs"))}

    def corrupt(files):
        altered = dict(files)
        altered["src/narg_prover.rs"] = files["src/narg_prover.rs"] + b"\n// altered\n"
        return altered
    fact("S5", "read", "every src/*.rs of the unpacked spongefish-0.8.0 read below equals the file in the .crate",
         [], unpacked_equals_crate, spongefish_files, [("one unpacked file altered", corrupt)])

    def backend(sources):
        cargo, lib, suites = sources
        default = re.search(r"(?m)^default = \[([^\]]*)\]", cargo).group(1)
        kept = R.blank(lib, keep_strings=True)
        alias = re.search(r'#\[cfg\(feature = "transcript-keccak"\)\]\s*pub type TranscriptSponge = ([^;]+);', kept).group(1)
        channel = re.search(r"pub type ProverChannel = ([^;]+);", kept).group(1)
        keccak = re.search(r"pub type Keccak = ([^;]+);", code(suites)).group(1)
        return ('"transcript-keccak"' in default and '"transcript-blake2b"' not in default, R.squash(alias), R.squash(channel), R.squash(keccak))
    fact("S6", "read", "the default transcript backend is spongefish's Keccak duplex sponge (H_FS of the proof), and a "
                       "ProverChannel is a jolt ProverState over it",
         (True, "spongefish::instantiations::Keccak", "jolt_transcript::ProverState<TranscriptSponge>",
          "DuplexSponge<permutations::KeccakF1600, 200, 136>"),
         backend, (tree["crates/akita-transcript/Cargo.toml"], tree["crates/akita-transcript/src/lib.rs"],
                   (SPONGEFISH / "src/instantiations/suites.rs").read_text()),
         [("default feature is blake2b", lambda s: (s[0].replace('default = ["transcript-keccak"', 'default = ["transcript-blake2b"'), s[1], s[2])),
          ("keccak alias points at Blake2b512", lambda s: (s[0], replace_once(s[1], "= spongefish::instantiations::Keccak;", "= jolt_transcript::Blake2b512;"), s[2]))])


# ---------------------------------------------------------------------------------------------------------------
# Part 1. Lemma 1.2: the absorb sites and the per-site counts
# ---------------------------------------------------------------------------------------------------------------

CONSTRUCTORS = {"new", "new_with_seed", "from_parts", "default", "from", "init", "with_permutation"}
EXTERNAL_FILES = (("spongefish", "src/narg_prover.rs"), ("spongefish", "src/duplex_sponge.rs"),
                  ("jolt", "prover.rs"), ("jolt", "transcript.rs"), ("jolt", "setup.rs"))
# Read for one fact only (A19); not part of the absorbing-function closure.
EXTRA_EXTERNAL = (("jolt", "pow.rs"),)


def external_sources():
    out = {}
    for root, rel in EXTERNAL_FILES + EXTRA_EXTERNAL:
        out[f"{root}:{rel}"] = (SPONGEFISH / rel).read_text() if root == "spongefish" else git(JOLT, "show", f"HEAD:{JOLT_SRC}{rel}")
    return out


def absorbing_primitives(sources):
    """Names of the non-constructor functions of the prover-side transcript API that reach a sponge absorb.

    Closure over the function bodies of spongefish's ProverState and duplex sponge and of jolt-transcript's prover,
    transcript and setup modules: a function is in the set when its body calls `absorb` or a function already in
    the set. Constructors are excluded here and counted by `creation_absorbs`.
    """
    names = {"absorb"}
    changed = True
    closure_files = {f"{root}:{rel}" for root, rel in EXTERNAL_FILES}
    while changed:
        changed = False
        for text in (sources[name] for name in sorted(closure_files)):
            for f in R.fns(code(text)):
                if f.body_start is None or f.name in names or f.name in CONSTRUCTORS:
                    continue
                if R.calls(f.body, names):
                    names.add(f.name)
                    changed = True
    return names


def creation_absorbs(sources):
    """Sponge absorbs of one ProverState construction: those of from_parts plus those of the sponge's init."""
    from_parts = fn_body(sources["spongefish:src/narg_prover.rs"], "from_parts")
    inits = [f for f in R.fns(code(sources["spongefish:src/duplex_sponge.rs"])) if f.name == "init" and f.body_start is not None]
    if len(inits) != 1 or len(R.calls(from_parts, {"init"})) != 1:
        raise ValueError("expected one init body and one init call")
    constructors = {name: [n for _, n in R.calls(fn_body(sources["spongefish:src/narg_prover.rs"], name), {"from_parts", "absorb"})]
                    for name in ("new", "new_with_seed")}
    if constructors != {"new": ["from_parts"], "new_with_seed": ["from_parts"]}:
        raise ValueError(f"constructors do not reduce to from_parts: {constructors}")
    return len(R.calls(from_parts, {"absorb"})) + len(R.calls(inits[0].body, {"absorb"}))


PROOF_SCRIPT_SITES = None


def proof_listed_sites():
    """The sites the proof lists: the keys of `classified` in fixes-final/code_facts.py (cited by Lemma 1.2 step 4)."""
    text = (OFF / "fixes-final" / "code_facts.py").read_text()
    return set(re.findall(r'"(akita-[a-z-]+/src/[^"]+\.rs:\d+)":', text))


def part1(tree, md):
    print("\n## 1. Lemma 1.2: absorb sites and per-site counts")
    ext = external_sources()
    listed = proof_listed_sites()

    primitives = fact(
        "A1", "read", "the prover-side transcript API of spongefish and jolt-transcript has exactly these absorbing "
        "functions (closure of `absorb` over function bodies, constructors apart)",
        {"absorb", "absorb_block", "append", "append_bytes", "append_values", "check_public_grind", "grind",
         "prover_message", "prover_message_as", "prover_message_with", "prover_messages", "prover_messages_as",
         "prover_messages_iter", "public_grind", "public_message", "public_message_as", "public_messages",
         "public_messages_iter", "send", "verifier_message_oracle"},
        absorbing_primitives, ext,
        [("a new absorbing method `prover_hint` in jolt prover.rs",
          lambda s: {**s, "jolt:prover.rs": s["jolt:prover.rs"] + "\nfn prover_hint(state: &mut S) { state.send(&0u8); }\n"}),
         ("public_message_as no longer absorbs",
          lambda s: {**s, "spongefish:src/narg_prover.rs": replace_once(
              s["spongefish:src/narg_prover.rs"], "        self.duplex_sponge_state.absorb(encode(message).as_ref());\n    }\n\n    /// Derive a verifier message by squeezing",
              "        let _ = encode(message);\n    }\n\n    /// Derive a verifier message by squeezing")})])

    def vec_append_receivers(t):
        out = {}
        for site, (name, _) in call_sites(t, {"append"}).items():
            rel, line = site.rsplit(":", 1)
            blanked = code(t["crates/" + rel])
            offset = [o for o, _ in R.calls(blanked, {"append"}) if R.line_of(blanked, o) == int(line)][0]
            out[site] = R.squash(re.search(r"([A-Za-z0-9_.\s]+)\.\s*$", blanked[max(0, offset - 80):offset]).group(1))
        return out
    fact("A2", "read", "the three `append` calls in production Akita code are Vec::append on these receivers, not "
                       "jolt's Transcript::append (their receivers are a tile list, a page list and a range list)",
         {"akita-cpu-backend/src/opaque/sumcheck/digit_range/direct_range_leaf/octet_prefix.rs:462": "initial.covered_tiles",
          "akita-cpu-backend/src/opaque/sumcheck/digit_range/direct_range_leaf/octet_prefix.rs:463": "initial.zero_pages",
          "akita-params/src/witness.rs:705": "alignment_ranges"},
         vec_append_receivers, tree,
         [("a transcript append in the prover", tree_append("crates/akita-prover/src/opening.rs",
                                                             "\nfn extra(state: &mut ProverChannel) { state.append(&0u64); }\n"))])

    direct_names = set(primitives) - {"append"}
    direct_expected = {
        "akita-transcript/src/proof_stream.rs:474": ("prover_message_with", "send_padded"),
        "akita-transcript/src/proof_stream.rs:497": ("prover_message_with", "receive_atoms"),
        "akita-transcript/src/proof_stream.rs:571": ("prover_message_with", "receive_byte_group"),
        "akita-transcript/src/proof_stream.rs:609": ("prover_message_with", "send_bounded_bytes"),
        "akita-transcript/src/proof_stream.rs:627": ("prover_message_with", "receive_bounded_bytes"),
        "akita-transcript/src/proof_stream.rs:945": ("prover_message_with", "commit"),
        "akita-transcript/src/proof_stream.rs:969": ("public_message_as", "new"),
        "akita-transcript/src/proof_stream.rs:992": ("grind", "grind"),
        "akita-transcript/src/proof_stream/channel.rs:82": ("public_message_as", "public"),
        "akita-transcript/src/proof_stream/channel.rs:123": ("public_message_as", "public"),
        "akita-transcript/src/proof_stream/nonce.rs:73": ("prover_message_with", "send_nonce"),
        "akita-transcript/src/proof_stream/nonce.rs:89": ("prover_message_with", "receive_nonce"),
        "akita-types/src/transcript_grinding/replay.rs:315": ("grind", "grind_query_inner"),
        "akita-types/src/transcript_grinding/replay.rs:449": ("grind", "preview_fold_response"),
    }
    direct = fact(
        "A3", "read", "every call of an absorbing transcript function in production Akita code (all crates, tests "
        "removed by brace matching) is one of these 14 sites, each in the named function",
        direct_expected, lambda t: call_sites(t, direct_names), tree,
        [("a raw absorb added after a `mod tests` block of proof_stream.rs",
          tree_append("crates/akita-transcript/src/proof_stream.rs", "\nfn stray(state: &mut ProverChannel) { state.public_message(&0u64); }\n")),
         ("a raw prover message added in akita-prover", tree_edit(
             "crates/akita-prover/src/opening.rs", "        Ok(())\n", "        grinding.state_mut().prover_message(&0u64);\n        Ok(())\n")),
         ("the commit absorb removed", tree_edit(
             "crates/akita-transcript/src/proof_stream.rs",
             "state.prover_message_with(\n            &self.argument,", "write_only(\n            &self.argument,"))])
    fact("A4", "read", "the proof's site list (the `classified` keys of fixes-final/code_facts.py) contains every one "
                       "of those 14 direct sites",
         set(), lambda t: set(call_sites(t, direct_names)) - listed, tree,
         [("a raw absorb added in akita-prover", tree_edit(
             "crates/akita-prover/src/opening.rs", "        Ok(())\n", "        grinding.state_mut().public_message(&0u64);\n        Ok(())\n"))])

    fact("A5", "read", "channels are constructed at two sites only: the live channel in new_prover_channel and the "
                       "detached channel in FoldPreview::new",
         {"akita-transcript/src/proof_stream.rs:240": ("ProverState::new", "new_prover_channel"),
          "akita-transcript/src/proof_stream.rs:966": ("ProverChannel::new_with_seed", "new")},
         lambda t: constructor_sites(t), tree,
         [("a second live channel in akita-prover", tree_append(
             "crates/akita-prover/src/opening.rs", "\nfn extra() -> ProverChannel { ProverChannel::new_with_seed(&id(), &x(), [0; 32]) }\n"))])

    def verifier_channels(t):
        out = dict(call_sites(t, {"new_verifier_channel", "standalone_verifier_channel"}))
        for rel in sorted(t):
            if production(rel):
                blanked = code(t[rel])
                for m in re.finditer(r"\b(?:VerifierState|VerifierChannel)\s*(?:::\s*<[^;{}()]*?>)?\s*::\s*(\w+)\s*\(", blanked):
                    enclosing = R.enclosing_fn(fns_of(blanked), m.start())
                    out[key_of(rel, R.line_of(blanked, m.start()))] = ("VerifierState::" + m.group(1), enclosing.name if enclosing else None)
        return out
    fact("A5b", "read", "no prover crate builds a verifier channel: the construction sites are the constructor itself, "
                        "the verifier's entry, and the standalone setup-batch verifier",
         {"akita-transcript/src/proof_stream.rs:249": ("VerifierState::new", "new_verifier_channel"),
          "akita-types/src/setup_claims/transcript.rs:114": ("new_verifier_channel", "standalone_verifier_channel"),
          "akita-verifier/src/fold/verify.rs:47": ("new_verifier_channel", "batched_verify"),
          "akita-verifier/src/setup_batch/mod.rs:37": ("standalone_verifier_channel", "verify_setup_batch_deferred")},
         verifier_channels, tree,
         [("the prover checks its own proof on a verifier channel", tree_append(
             "crates/akita-prover/src/opening.rs", "\nfn self_check(p: &[u8]) { let _ = akita_transcript::new_verifier_channel(b\"s\", p); }\n"))])

    wrapper_expected = {
        "akita-transcript/src/proof_stream.rs:652": ("public", "public_bytes"),
        "akita-transcript/src/proof_stream.rs:674": ("public", "public_fields"),
        "akita-transcript/src/proof_stream.rs:699": ("public", "public_extensions"),
    }
    fact("A6", "read", "ProofChannel::public (the only public absorb of a live channel) is called at three sites: the "
                       "helpers public_bytes, public_fields and public_extensions",
         wrapper_expected, lambda t: call_sites(t, {"public"}), tree,
         [("a fourth helper", tree_append("crates/akita-transcript/src/proof_stream.rs",
                                          "\npub fn public_words<S: ProofChannel>(state: &mut S, bytes: &[u8]) { state.public(bytes); }\n"))])

    helper_names = {"public_bytes", "public_fields", "public_extensions", "bind_instance", "bind_outer_statement"}

    def prover_side(t):
        return {site: value for site, value in call_sites(t, helper_names).items() if not site.startswith("akita-verifier/")}
    helper_expected = {
        "akita-transcript/src/proof_stream.rs:270": ("public_bytes", "bind_instance"),
        "akita-prover/src/protocol/prove/execution.rs:368": ("bind_instance", "batched_prove_embedded"),
        "akita-prover/src/protocol/prove/execution.rs:371": ("bind_outer_statement", "batched_prove_embedded"),
        "akita-prover/src/opening.rs:243": ("public_bytes", "append_to"),
        "akita-prover/src/opening.rs:254": ("public_extensions", "append_to"),
        "akita-prover/src/protocol/prove/fold/mod.rs:247": ("public_extensions", "prepare_fold"),
        "akita-prover/src/protocol/prove/fold/mod.rs:260": ("public_extensions", "prepare_fold"),
        "akita-prover/src/protocol/prove/fold/sumcheck.rs:722": ("bind_outer_statement", "prepare_stage3_session"),
        "akita-prover/src/protocol/prove/suffix.rs:252": ("public_extensions", "prove_terminal_suffix"),
        "akita-prover/src/protocol/prove/suffix.rs:290": ("public_extensions", "prove_terminal_suffix"),
        "akita-types/src/eor_sites.rs:106": ("public_extensions", "eor_prefix"),
        "akita-types/src/stage3_sites.rs:30": ("public_bytes", "stage3_public_slot"),
        "akita-sumcheck/src/proof_stream.rs:132": ("public_extensions", "prove_sumcheck"),
        "akita-sumcheck/src/proof_stream.rs:209": ("public_extensions", "verify_sumcheck_rounds"),
        "akita-sumcheck/src/proof_stream.rs:247": ("public_extensions", "prove_eq_factored_sumcheck"),
        "akita-sumcheck/src/proof_stream.rs:325": ("public_extensions", "verify_eq_factored_sumcheck_rounds"),
        "akita-types/src/setup_claims/transcript.rs:99": ("bind_instance", "standalone_prover_channel"),
        "akita-types/src/setup_claims/transcript.rs:115": ("bind_instance", "standalone_verifier_channel"),
        "akita-types/src/setup_claims/transcript.rs:132": ("public_bytes", "bind_outer_statement"),
    }
    helpers = fact(
        "A7", "read", "outside akita-verifier, the public helpers and the two bind functions are called at exactly "
        "these sites, each in the named function",
        helper_expected, prover_side, tree,
        [("a new public absorb in the fold prover", tree_edit(
            "crates/akita-prover/src/protocol/prove/fold/mod.rs", "    if reduction.is_none() {\n        akita_transcript::public_extensions",
            "    akita_transcript::public_bytes(grinding.state_mut(), site, b\"x\")?;\n    if reduction.is_none() {\n        akita_transcript::public_extensions")),
         ("the terminal opening absorb removed", tree_edit(
             "crates/akita-prover/src/protocol/prove/suffix.rs",
             "akita_transcript::public_extensions::<F, E, _>(\n                        grinding.state_mut(),\n                        akita_types::FoldSite::TerminalOpening",
             "drop((\n                        grinding.state_mut(),\n                        akita_types::FoldSite::TerminalOpening"))])
    helper_sites = set(helpers or {})
    fact("A8", "read", "the proof's site list covers every one of those sites, apart from the two prover-side callers "
                       "of bind_outer_statement (referee-fixes.md error 2: setup batch only, none at C1)",
         {"akita-prover/src/protocol/prove/execution.rs:371", "akita-prover/src/protocol/prove/fold/sumcheck.rs:722"},
         lambda t: set(prover_side(t)) - listed, tree,
         [("a new public absorb in the fold prover", tree_edit(
             "crates/akita-prover/src/protocol/prove/fold/mod.rs", "    if reduction.is_none() {\n        akita_transcript::public_extensions",
             "    akita_transcript::public_bytes(grinding.state_mut(), site, b\"x\")?;\n    if reduction.is_none() {\n        akita_transcript::public_extensions"))])
    fact("A9", "read", "every site the proof lists outside akita-verifier exists as a direct, wrapper or helper site",
         set(), lambda t: {s for s in listed if not s.startswith("akita-verifier/")}
         - set(call_sites(t, direct_names)) - set(call_sites(t, {"public"})) - set(prover_side(t)), tree,
         [("a listed site moved by one line", tree_edit("crates/akita-types/src/stage3_sites.rs", "    public_bytes(\n", "\n    public_bytes(\n"))])
    del helper_sites

    loop_sites = ("akita-prover/src/opening.rs:243", "akita-prover/src/opening.rs:254",
                  "akita-prover/src/protocol/prove/fold/mod.rs:247", "akita-prover/src/protocol/prove/fold/mod.rs:260",
                  "akita-prover/src/protocol/prove/suffix.rs:252", "akita-prover/src/protocol/prove/suffix.rs:290",
                  "akita-types/src/eor_sites.rs:106", "akita-types/src/stage3_sites.rs:30",
                  "akita-sumcheck/src/proof_stream.rs:132", "akita-sumcheck/src/proof_stream.rs:247",
                  "akita-prover/src/protocol/prove/execution.rs:368", "akita-transcript/src/proof_stream.rs:270")

    tracked = (set(primitives) | helper_names | {"send_padded", "send_nonce", "send_atoms", "send_bounded_bytes", "send_byte_group",
                                                "send_field_group", "exchange_extension_group", "new_prover_channel", "new_with_seed",
                                                "stage3_public_slot", "eor_prefix", "bind_outer_prefix", "preview_fold_response",
                                                "commit_fold_response", "ext_challenges", "ext_challenge", "challenge_vector",
                                                "prove_sumcheck", "prove_eq_factored_sumcheck"}) - {"absorb", "append", "send", "grind"}
    reference = re.compile(r"(?<![A-Za-z0-9_])(" + "|".join(sorted(tracked, key=len, reverse=True)) + r")(?![A-Za-z0-9_])")

    def uncalled_references(t):
        """Uses of a tracked name that are neither a call, a definition nor an unrenamed import or re-export."""
        out = []
        for rel in sorted(t):
            if not production(rel):
                continue
            blanked = code(t[rel])
            for m in reference.finditer(blanked):
                if re.match(r"\s*(::\s*<[^;{}()]*?>)?\s*\(", blanked[m.end():m.end() + 200]):
                    continue
                if re.search(r"\bfn\s+$", blanked[max(0, m.start() - 8):m.start()]):
                    continue
                statement_start = max(blanked.rfind(";", 0, m.start()), blanked.rfind("}", 0, m.start()), blanked.rfind("]", 0, m.start())) + 1
                statement = R.squash(blanked[statement_start:blanked.find(";", m.end())])
                imported = re.match(r"(pub(\([a-z]+\))? )?use ", statement) is not None
                if imported and not re.search(r"\b" + m.group(1) + r" as \w", statement):
                    continue
                out.append(f"{key_of(rel, R.line_of(blanked, m.start()))} {m.group(1)}")
            for m in re.finditer(r"::\s*public\b(?!\s*(::\s*<[^;{}()]*?>)?\s*\()", blanked):
                out.append(f"{key_of(rel, R.line_of(blanked, m.start()))} ::public")
        return out
    fact("A20", "read", "no absorbing function, helper or wrapper is renamed on import or used as a value (passed "
                        "uncalled), so the call-site scans above see every use of these names",
         [], uncalled_references, tree,
         [("a helper imported under another name", tree_append("crates/akita-prover/src/opening.rs", "\nuse akita_transcript::public_bytes as pb;\n")),
          ("an absorbing function passed as a value", tree_append("crates/akita-prover/src/opening.rs", "\nfn each(xs: &[u32], s: &mut ProverChannel) { xs.iter().for_each(|x| apply(s, *x, akita_transcript::send_nonce)); }\n")),
          ("the trait method taken as a path", tree_append("crates/akita-prover/src/opening.rs", "\nfn f() { let g = ProofChannel::public; }\n"))])

    def loops_at(t):
        found = call_sites(t, helper_names, loops=True)
        return {site: found[site][2] for site in loop_sites}
    fact("A10", "read", "loop structure at each prover-side public absorb: the root digest and root point and the group "
                        "point run once per claim group, every other site once per call of its function",
         {"akita-prover/src/opening.rs:243": ["for (group_index, (commitment, digest)) in commitments.into_iter().zip(digests).enumerate()"],
          "akita-prover/src/opening.rs:254": ["for (group_index, group_claims) in self.opening_claims.groups().iter().enumerate()"],
          "akita-prover/src/protocol/prove/fold/mod.rs:247": ["for (group_index, prepared) in prepared_group_openings.iter().enumerate()"],
          "akita-prover/src/protocol/prove/fold/mod.rs:260": [],
          "akita-prover/src/protocol/prove/suffix.rs:252": [], "akita-prover/src/protocol/prove/suffix.rs:290": [],
          "akita-types/src/eor_sites.rs:106": [], "akita-types/src/stage3_sites.rs:30": [],
          "akita-sumcheck/src/proof_stream.rs:132": [], "akita-sumcheck/src/proof_stream.rs:247": [],
          "akita-prover/src/protocol/prove/execution.rs:368": [], "akita-transcript/src/proof_stream.rs:270": []},
         loops_at, tree,
         [("the sum-check claim absorbed once per round", tree_edit(
             "crates/akita-sumcheck/src/proof_stream.rs",
             "    public_extensions::<F, E, _>(channel.state_mut(), claim_site, slice::from_ref(&claim))?;\n\n    let mut challenges = Vec::with_capacity(num_rounds);",
             "    for _ in 0..num_rounds { public_extensions::<F, E, _>(channel.state_mut(), claim_site, slice::from_ref(&claim))?; }\n\n    let mut challenges = Vec::with_capacity(num_rounds);"))])

    sumcheck_names = {"prove_sumcheck", "prove_eq_factored_sumcheck"}

    def sumcheck_sites(t):
        return call_sites(t, sumcheck_names, loops=True)
    sumcheck_expected = {
        "akita-prover/src/protocol/prove/fold/sumcheck.rs:239": ("prove_eq_factored_sumcheck", "prove_stage1", ["for stage_index in 0..product_count"]),
        "akita-prover/src/protocol/prove/fold/sumcheck.rs:353": ("prove_sumcheck", "prove_stage1", []),
        "akita-prover/src/protocol/prove/fold/sumcheck.rs:404": ("prove_eq_factored_sumcheck", "prove_stage1", []),
        "akita-prover/src/protocol/prove/fold/sumcheck.rs:593": ("prove_sumcheck", "prove_stage2", []),
        "akita-prover/src/protocol/prove/fold/sumcheck.rs:804": ("prove_sumcheck", "prove_stage3", []),
        "akita-prover/src/protocol/prove/opening_reduction.rs:112": ("prove_sumcheck", "prove_extension_opening_reduction", []),
        "akita-prover/src/setup_batch/mod.rs:32": ("prove_sumcheck", "prove_setup_batch", []),
    }
    fact("A11", "read", "the sum-check provers (one claim absorb each) are called at seven sites: five in the fold "
                        "stages (the first in a loop over the product stages), one in the extension-opening reduction, "
                        "and one in prove_setup_batch, which the proof does not list",
         sumcheck_expected, sumcheck_sites, tree,
         [("a second sum-check in Stage 2", tree_edit(
             "crates/akita-prover/src/protocol/prove/fold/sumcheck.rs", "    let (sumcheck_challenges, claim) = akita_sumcheck::prove_sumcheck::<F, E, _, _>(\n        &mut kernel,\n        &mut channel,\n        akita_sumcheck::SumcheckShape::new(num_rounds, 3)?,",
             "    let _ = akita_sumcheck::prove_sumcheck::<F, E, _, _>(&mut kernel, &mut channel, shape, 0)?; let (sumcheck_challenges, claim) = akita_sumcheck::prove_sumcheck::<F, E, _, _>(\n        &mut kernel,\n        &mut channel,\n        akita_sumcheck::SumcheckShape::new(num_rounds, 3)?,")),
          ("the Stage 2 sum-check inside a loop", tree_edit(
              "crates/akita-prover/src/protocol/prove/fold/sumcheck.rs", "    let (sumcheck_challenges, claim) = akita_sumcheck::prove_sumcheck::<F, E, _, _>(\n        &mut kernel,\n        &mut channel,\n        akita_sumcheck::SumcheckShape::new(num_rounds, 3)?,",
              "    for _ in 0..2 { let _ = akita_sumcheck::prove_sumcheck::<F, E, _, _>(&mut kernel, &mut channel, shape, 0)?; }\n    let (sumcheck_challenges, claim) = akita_sumcheck::prove_sumcheck::<F, E, _, _>(\n        &mut kernel,\n        &mut channel,\n        akita_sumcheck::SumcheckShape::new(num_rounds, 3)?,"))])

    def max_products(text):
        body = fn_body(text, "product_stage_arities")
        arms = re.findall(r"=>\s*&\[([^\]]*)\]", body)
        if not arms:
            raise LookupError("no arity arms")
        return max(len([x for x in arm.split(",") if x.strip()]) for arm in arms)
    products = fact("A12", "read", "a digit-range plan has at most two product stages (longest arm of product_stage_arities)",
                    2, max_products, tree["crates/akita-params/src/layout/digit_range.rs"],
                    [text_mut("a three-stage arm", "6 => &[2, 4],", "6 => &[2, 2, 4],")])

    def per_level_sumchecks(inputs):
        t, product_bound = inputs
        total = 0
        fold_path = {"prove_stage1", "prove_stage2", "prove_stage3", "prove_extension_opening_reduction"}
        for site, (_, enclosing, loops) in sumcheck_sites(t).items():
            if enclosing == "prove_setup_batch":
                body = fn_body(t["crates/akita-prover/src/setup_batch/mod.rs"], "prove_setup_batch")
                own = ordered(body, {"own channel": r"let mut channel = standalone_prover_channel::<F, E>\(", "grinding on it": r"ProverGrinding::new\(&mut channel, &plan\)", "sum-check": r"prove_sumcheck::<"})
                if own != ["own channel", "grinding on it", "sum-check"]:
                    raise ValueError(f"prove_setup_batch does not run on its own channel: {own}")
                continue
            if enclosing not in fold_path:
                raise ValueError(f"sum-check site {site} in unclassified function {enclosing}")
            if loops == ["for stage_index in 0..product_count"]:
                total += product_bound
            elif loops:
                raise ValueError(f"unbounded loop at {site}: {loops}")
            else:
                total += 1
        return total
    per_level_proof = proof_number(md, r"one claim per sum-check, at most (\d+) per fold level")
    fact("A13", "exact", "sum-check claims per fold level: two product stages, both leaf branches, Stage 2, Stage 3 and "
                         "the extension-opening reduction (prove_setup_batch's sum-check runs on its own channel)",
         per_level_proof, per_level_sumchecks, (tree, products),
         [("three product stages", lambda s: (s[0], 3)),
          ("a second sum-check in Stage 2", lambda s: (tree_edit(
              "crates/akita-prover/src/protocol/prove/fold/sumcheck.rs", "    let (sumcheck_challenges, claim) = akita_sumcheck::prove_sumcheck::<F, E, _, _>(\n        &mut kernel,\n        &mut channel,\n        akita_sumcheck::SumcheckShape::new(num_rounds, 3)?,",
              "    let _ = akita_sumcheck::prove_sumcheck::<F, E, _, _>(&mut kernel, &mut channel, shape, 0)?; let (sumcheck_challenges, claim) = akita_sumcheck::prove_sumcheck::<F, E, _, _>(\n        &mut kernel,\n        &mut channel,\n        akita_sumcheck::SumcheckShape::new(num_rounds, 3)?,")(s[0]), s[1])),
          ("prove_setup_batch proves on a caller's channel", lambda s: (tree_edit(
              "crates/akita-prover/src/setup_batch/mod.rs", "    let mut channel = standalone_prover_channel::<F, E>(session, statement, &plan)?;", "    let channel = outer;")(s[0]), s[1]))])

    wrapper_callers_expected = {
        "new_prover_channel": {"akita-pcs/src/scheme/mod.rs:161": "batched_prove",
                               "akita-prover/src/protocol/prove/execution.rs:260": "batched_prove",
                               "akita-types/src/setup_claims/transcript.rs:98": "standalone_prover_channel"},
        "standalone_prover_channel": {"akita-prover/src/setup_batch/mod.rs:28": "prove_setup_batch"},
        "eor_prefix": {"akita-prover/src/protocol/prove/opening_reduction.rs:68": "prove_extension_opening_reduction"},
        "stage3_public_slot": {"akita-prover/src/protocol/prove/fold/sumcheck.rs:716": "prepare_stage3_session",
                               "akita-types/src/setup_claims/transcript.rs:172": "bind_outer_prefix"},
        "bind_outer_prefix": {"akita-prover/src/protocol/prove/fold/sumcheck.rs:681": "prepare_stage3_session"},
        "prepare_stage3_session": {"akita-prover/src/protocol/prove/fold/sumcheck.rs:774": "prove_stage3"},
        "prove_extension_opening_reduction": {"akita-prover/src/protocol/prove/fold/mod.rs:115": "prepare_fold",
                                              "akita-prover/src/protocol/prove/suffix.rs:233": "prove_terminal_suffix"},
        "prove_stage1": {"akita-prover/src/protocol/prove/fold/mod.rs:766": "prove_fold"},
        "prove_stage2": {"akita-prover/src/protocol/prove/fold/mod.rs:825": "prove_fold"},
        "prove_stage3": {"akita-prover/src/protocol/prove/fold/mod.rs:855": "prove_fold"},
        "preview_fold_response": {"akita-prover/src/protocol/fold_grind.rs:102": "sample_terminal_fold_response",
                                  "akita-prover/src/protocol/fold_grind.rs:236": "replay_multi_group_fold_decompose_witnesses"},
        "commit_fold_response": {"akita-prover/src/protocol/fold_grind.rs:138": "sample_terminal_fold_response",
                                 "akita-prover/src/protocol/fold_grind.rs:289": "replay_multi_group_fold_decompose_witnesses"},
    }

    def wrapper_callers(t):
        out = {name: {} for name in wrapper_callers_expected}
        for site, (name, enclosing) in call_sites(t, set(wrapper_callers_expected)).items():
            if not site.startswith("akita-verifier/"):
                out[name][site] = enclosing
        return out
    fact("A14", "read", "prover-side callers of the functions that hold a channel construction, a public absorb, a "
                        "preview or a commit. Two routes are not in the proof's list: the Stage 3 slot through "
                        "bind_outer_prefix, and the standalone channel of prove_setup_batch",
         wrapper_callers_expected, wrapper_callers, tree,
         [("a second Stage 3 in prove_fold", tree_edit(
             "crates/akita-prover/src/protocol/prove/fold/mod.rs", "fn prove_fold", "fn again() { let _ = prove_stage3(); }\n\nfn prove_fold")),
          ("a third live channel in akita-prover", tree_append("crates/akita-prover/src/opening.rs", "\nfn extra() { let _ = akita_transcript::new_prover_channel(b\"x\"); }\n")),
          ("a third preview site", tree_append("crates/akita-prover/src/protocol/fold_grind.rs",
                                               "\nfn extra(g: &mut G) { let _ = g.preview_fold_response(site(), 0); }\n"))])

    def stage3_branches(text):
        body = fn_body(text, "prepare_stage3_session")
        inherited = re.search(r"if let Some\(inherited\) = inherited \{", body)
        block_end = R.match_brace(body, inherited.end() - 1)
        batch = re.search(r"if let Some\(statement\) = batch_statement \{", body)
        batch_end = R.match_brace(body, batch.end() - 1)
        where = {name: [m.start() for m in re.finditer(pattern, body)] for name, pattern in (
            ("bind_outer_prefix", r"bind_outer_prefix\("), ("leave the block", r"break 'prepare"), ("stage3_public_slot", r"stage3_public_slot\("),
            ("bind_outer_statement", r"bind_outer_statement::<"), ("batch statement set", r"batch_statement = Some\("))}
        inside = lambda o: inherited.end() <= o < block_end
        return ([inside(o) for o in where["bind_outer_prefix"]], [inside(o) for o in where["leave the block"]],
                [inside(o) for o in where["stage3_public_slot"]], [inside(o) for o in where["batch statement set"]],
                [batch.end() <= o < batch_end for o in where["bind_outer_statement"]],
                R.squash(re.search(r"let mut batch_statement = ([^;]+);", body).group(1)))
    fact("A14b", "read", "in the Stage 3 session the bind_outer_prefix slot absorb and the bind_outer_statement absorb run "
                         "only when the fold inherits a setup batch (and that branch leaves before the ordinary slot "
                         "absorb), so a fold absorbs at most one Stage 3 slot, and without a setup batch nothing else",
         ([True], [True], [False], [True], [True], "None"), stage3_branches, tree["crates/akita-prover/src/protocol/prove/fold/sumcheck.rs"],
         [text_mut("the outer statement bound without a setup batch", "    if let Some(statement) = batch_statement {\n        use akita_types::setup_claims::transcript;\n        transcript::bind_outer_statement::<F, E, _>(grinding.state_mut(), level, &statement)?;",
                   "    transcript::bind_outer_statement::<F, E, _>(grinding.state_mut(), level, &statement)?;\n    if let Some(statement) = batch_statement {\n        use akita_types::setup_claims::transcript;"),
          text_mut("the inherited branch falls through to the ordinary slot absorb", "            batch_statement = Some(statement);\n            break 'prepare (outer, prepared, rounds);\n", "            batch_statement = Some(statement);\n")])

    def preview_context(t):
        rel = "crates/akita-prover/src/protocol/fold_grind.rs"
        blanked = code(t[rel])
        out = []
        for offset, _ in R.calls(blanked, {"preview_fold_response"}):
            f = R.enclosing_fn(fns_of(blanked), offset)
            local = offset - f.body_start
            out.append((R.line_of(blanked, offset), enclosing_loops(f.body, local), enclosing_call(f.body, local)))
        return out
    fact("A15", "read", "each of the two preview sites is the body of the closure passed to "
                        "first_jointly_accepted_nonce, outside any loop: one preview per candidate nonce",
         [(102, [], "first_jointly_accepted_nonce"), (236, [], "first_jointly_accepted_nonce")], preview_context, tree,
         [("two previews per candidate", tree_edit(
             "crates/akita-prover/src/protocol/fold_grind.rs",
             "            let mut preview_state = grinding.preview_fold_response(site, nonce)?;\n            let work",
             "            for _ in 0..2 { let _ = grinding.preview_fold_response(site, nonce)?; }\n            let mut preview_state = grinding.preview_fold_response(site, nonce)?;\n            let work"))])

    replay = "crates/akita-types/src/transcript_grinding/replay.rs"
    stream = "crates/akita-transcript/src/proof_stream.rs"

    def preview_steps(inputs):
        t, sources = inputs
        make = ordered(fn_body(t[replay], "preview_fold_response"), {"FoldPreview::new": r"FoldPreview::new\(", "grind": r"preview\.grind\("})
        if make != ["FoldPreview::new", "grind"]:
            raise ValueError(f"preview_fold_response is {make}")
        impl_start = code(t[stream]).index("impl FoldPreview")
        fold_preview = [f for f in fns_of(code(t[stream])) if f.start > impl_start and f.body_start is not None]
        new = next(f for f in fold_preview if f.name == "new")
        grind = next(f for f in fold_preview if f.name == "grind")
        constructions = len(re.findall(r"\b(?:ProverChannel|ProverState)\s*::\s*(?:new_with_seed|new|from_parts)\s*\(", new.body))
        new_absorbs = len(R.calls(new.body, set(primitives)))
        grind_calls = len(R.calls(grind.body, {"grind"}))
        jolt_grind = fn_body(sources["jolt:prover.rs"], "grind")
        accepted = [n for _, n in R.calls(jolt_grind, set(primitives) - {"verifier_message_oracle"})]
        oracle = fn_body(sources["jolt:prover.rs"], "verifier_message_oracle")
        on_clone = bool(re.search(r"let mut sponge = snapshot\.clone\(\);\s*let _ = sponge\.absorb\(candidate\);", oracle))
        if not on_clone or R.calls(oracle, {"prover_message_with", "public_message"}):
            raise ValueError("the proof-of-work oracle does not absorb on a clone")
        return constructions * (1 + creation_absorbs(sources)) + new_absorbs + grind_calls * len(accepted)
    preview_proof = proof_number(md, r"\*\*Previews: (\d+) per fold attempt")
    preview_real = fact("A16", "read", "digest steps of one preview: one detached channel (1 + its creation absorbs), the nonce word, "
                        "and the one accepted counter of jolt's grind, whose candidates are absorbed on clones",
         preview_proof, preview_steps, (tree, ext),
         [("the preview absorbs a second word", lambda s: (tree_edit(
             stream, "        state.public_message_as(&NonceAtom::new(nonce), |nonce| nonce.word());\n",
             "        state.public_message_as(&NonceAtom::new(nonce), |nonce| nonce.word());\n        state.public_message_as(&NonceAtom::new(nonce), |nonce| nonce.word());\n")(s[0]), s[1])),
          ("jolt's grind absorbs every candidate on the live state", lambda s: (s[0], {**s[1], "jolt:prover.rs": replace_once(
              s[1]["jolt:prover.rs"], "        ProverState::prover_message_with(\n            self,\n            &nonce,",
              "        ProverState::public_message(self, &nonce);\n        ProverState::prover_message_with(\n            self,\n            &nonce,")})),
          ("the proof-of-work oracle absorbs on the live sponge", lambda s: (s[0], {**s[1], "jolt:prover.rs": replace_once(
              s[1]["jolt:prover.rs"], "let mut sponge = snapshot.clone();", "let sponge = &mut live;")}))])

    creation_proof = proof_number(md, r"\*\*Creation of the live channel: (\d+)\.\*\*")
    fact("A17", "read", "digest steps of creating a channel: d := H_dig(T_DIG) of E0 (specification, 1) plus the sponge "
                        "absorbs of the session identifier (init) and of the instance (from_parts)",
         creation_proof, lambda s: 1 + creation_absorbs(s), ext,
         [("from_parts absorbs the instance twice", lambda s: {**s, "spongefish:src/narg_prover.rs": replace_once(
             s["spongefish:src/narg_prover.rs"], "        duplex_sponge_state.absorb(encoded.as_ref());\n        Self {",
             "        duplex_sponge_state.absorb(encoded.as_ref());\n        duplex_sponge_state.absorb(encoded.as_ref());\n        Self {")}),
          ("init does not absorb the session identifier", lambda s: {**s, "spongefish:src/duplex_sponge.rs": replace_once(
              s["spongefish:src/duplex_sponge.rs"], "        sponge.absorb(P::U::encode_bytes(session_id).as_ref());\n        sponge\n",
              "        sponge\n")})])

    def skip_empty(t):
        send_padded = R.squash(fn_body(t[stream], "send_padded"))
        channel = code(t["crates/akita-transcript/src/proof_stream/channel.rs"])
        impl_start = channel.index("impl ProofChannel for ProverChannel")
        public = next(f for f in fns_of(channel) if f.name == "public" and f.start > impl_start)
        commit_args = args_of(fn_body(t[stream], "commit"), r"state\.prover_message_with\(")
        return (send_padded.startswith("{ if wire.is_empty() { return; } state.prover_message_with("),
                R.squash(public.body), commit_args[1])
    fact("A18", "read", "send_padded returns before absorbing an empty message; the prover's ProofChannel::public "
                        "absorbs only nonempty bytes; FoldWork::commit absorbs the empty string",
         (True, "{ if !bytes.is_empty() { self.public_message_as(bytes, word_padded); } }", "|_| [0u8; 0]"), skip_empty, tree,
         [("send_padded absorbs the empty message", tree_edit(stream, "    if wire.is_empty() {\n        return;\n    }\n    state.prover_message_with", "    state.prover_message_with")),
          ("public absorbs the empty message", tree_edit("crates/akita-transcript/src/proof_stream/channel.rs",
                                                         "        if !bytes.is_empty() {\n            self.public_message_as(bytes, word_padded);\n        }\n    }\n\n    fn exchange<T: Encoding + FromNarg + Copy>(\n        &mut self,\n        messages: &mut [T],\n    ) -> Result<(), AkitaError> {\n        send_atoms",
                                                         "        self.public_message_as(bytes, word_padded);\n    }\n\n    fn exchange<T: Encoding + FromNarg + Copy>(\n        &mut self,\n        messages: &mut [T],\n    ) -> Result<(), AkitaError> {\n        send_atoms")),
          ("commit absorbs the argument bytes", tree_edit(stream, "            |_| [0u8; 0],", "            |argument| argument.clone(),"))])

    def writes_proof_bytes(inputs):
        t, sources = inputs
        nonce = "crates/akita-transcript/src/proof_stream/nonce.rs"
        out = {
            "send_padded": args_of(fn_body(t[stream], "send_padded"), r"state\.prover_message_with\(")[2],
            "length_word": args_of(fn_body(t[stream], "send_bounded_bytes"), r"state\.prover_message_with\(")[2],
            "send_nonce": args_of(fn_body(t[nonce], "send_nonce"), r"state\.prover_message_with\(")[2],
            "jolt_grind": args_of(fn_body(sources["jolt:prover.rs"], "grind"), r"ProverState::prover_message_with\(")[3],
        }
        wire = R.squash(fn_body(t[nonce], "wire"))
        first_pass = re.search(r"for slot in &mut encoded\.bytes \{(.*?)encoded\.len \+= 1; if value == 0 \{ break; \}", wire)
        blanked = code(sources["jolt:pow.rs"])
        leb = R.squash(next(f for f in fns_of(blanked) if f.name == "new" and f.start > blanked.index("impl Leb128")).body)
        jolt_pass = re.search(r"let mut len = 0; for byte in &mut bytes \{(.*?)len \+= 1;", leb)
        return (out, first_pass is not None and "break" not in first_pass.group(1) and "continue" not in first_pass.group(1),
                jolt_pass is not None and jolt_pass.group(1).strip() == "")
    fact("A19", "read", "each of the four prover-message sites outside commit appends its message to the proof bytes; "
                        "Akita's nonce encoder and jolt's Leb128 both count a byte before they can stop, so a nonce "
                        "and a proof-of-work counter are at least one byte each",
         ({"send_padded": "|wire, out| out.extend_from_slice(wire)",
           "length_word": "|len, out| out.extend_from_slice(&len.to_le_bytes())",
           "send_nonce": "|nonce, out| out.extend_from_slice(nonce.wire().as_ref())",
           "jolt_grind": "|&nonce, narg| narg.extend_from_slice(Leb128::new(nonce).as_bytes())"}, True, True),
         writes_proof_bytes, (tree, ext),
         [("send_nonce writes nothing", lambda s: (tree_edit(
             "crates/akita-transcript/src/proof_stream/nonce.rs", "|nonce, out| out.extend_from_slice(nonce.wire().as_ref()),", "|_nonce, _out| {},")(s[0]), s[1])),
          ("the nonce loop may stop before counting a byte", lambda s: (tree_edit(
              "crates/akita-transcript/src/proof_stream/nonce.rs", "            *slot = byte;\n            encoded.len += 1;",
              "            if value == 0 {\n                break;\n            }\n            *slot = byte;\n            encoded.len += 1;")(s[0]), s[1])),
          ("jolt's LEB128 may stop before counting a byte", lambda s: (s[0], {**s[1], "jolt:pow.rs": replace_once(
              s[1]["jolt:pow.rs"], "            len += 1;\n            if value < 0x80 {\n                *byte = value as u8;\n                break;\n            }",
              "            if value < 0x80 {\n                *byte = value as u8;\n                break;\n            }\n            len += 1;")}))])
    return primitives, preview_real


def constructor_sites(tree):
    out = {}
    pattern = re.compile(r"\b((?:ProverState|ProverChannel|JoltProverState)\s*(?:::\s*<[^;{}()]*?>)?\s*::\s*(?:new|new_with_seed|from_parts|default|from|init))\s*\(|"
                         r"\b(prover_transcript|ProverInit::init)\s*\(")
    for rel in sorted(tree):
        if not production(rel):
            continue
        blanked = code(tree[rel])
        for m in pattern.finditer(blanked):
            enclosing = R.enclosing_fn(fns_of(blanked), m.start())
            out[key_of(rel, R.line_of(blanked, m.end()))] = (R.squash(m.group(1) or m.group(2)).replace(" ", ""), enclosing.name if enclosing else None)
    return out


# ---------------------------------------------------------------------------------------------------------------
# Part 2. Lemma 1.2 from runs, and the total
# ---------------------------------------------------------------------------------------------------------------

def families(stream_text):
    return {m.group(1): int(m.group(2)) for m in re.finditer(r"pub const SITE_FAMILY_([A-Z0-9_]+): u32 = (\d+);", code(stream_text))}


def part2(tree, md, primitives, preview_real):
    print("\n## 2. Lemma 1.2 from runs of pristine code, and the total")
    plan_log = (RUNS / "plan_dump_pristine.log").read_text()
    pristine_log = (RUNS / "events_all_pristine_nv30.log").read_text()
    probe_log = (RUNS / "events_all_probe_nv30.log").read_text()
    fam = families(tree["crates/akita-transcript/src/proof_stream.rs"])

    def ran_clean(logs):
        return [(log_scalar(log, "exit"), "verified=true" in log if "num_vars" in log else True) for log in logs]
    fact("R1", "run", "the three runs exited 0 and both prove-and-verify runs verified",
         [("0", True), ("0", True), ("0", True)], ran_clean, (plan_log, pristine_log, probe_log),
         [("the instrumented run failed", lambda s: (s[0], s[1], s[2].replace("exit=0", "exit=101"))),
          ("the pristine run did not verify", lambda s: (s[0], s[1].replace("verified=true", "verified=false"), s[2]))])

    def same_events(logs):
        a, b = logs
        return (events(a, "prover") == events(b, "prover"), events(a, "verifier") == events(b, "verifier"),
                log_scalar(a, "proof_len_bytes") == log_scalar(b, "proof_len_bytes"),
                events(a, "prover") == events(a, "verifier"))
    fact("R2", "run", "the counters change nothing: the instrumented run has the pristine run's event stream and proof "
                      "length, and the verifier's stream equals the prover's",
         (True, True, True, True), same_events, (pristine_log, probe_log),
         [("one event differs in the instrumented run", lambda s: (s[0], replace_once(s[1], "[prover] 3\tPublicValue\tfamily=9", "[prover] 3\tPublicValue\tfamily=8"))),
          ("the verifier saw one more absorb", lambda s: (renumber_after(
              s[0], "verifier", 3, "PublicValue\tfamily=9\tinvocation=0\tlevel=0\tstage=3\tround=0\tgroup=0\tdetail=0\tatoms=4\tbytes=16\tchallenge_bytes=0"), s[1]))])

    def probe_vs_events(logs):
        log, plan = logs
        counts, rows = probe(log), events(log, "prover")

        def n(kind, nonempty=False):
            return sum(1 for r in rows if r["kind"] == kind and (r["bytes"] > 0 or not nonempty))
        fold_work = sum(1 for r in plan_runs(plan) if r[2] == "FoldChallengeWork")
        return {"live_channel_new": counts["live_channel_new"],
                "send_padded - ProofAtoms events": counts["send_padded"] - n("ProofAtoms"),
                "length_word - ProofLength events": counts["length_word"] - n("ProofLength"),
                "send_nonce - FoldResponseNonce events": counts["send_nonce"] - n("FoldResponseNonce"),
                "commit_empty - FoldResponseNonce events": counts["commit_empty"] - n("FoldResponseNonce"),
                "public_nonempty - PublicValue events with bytes": counts["public_nonempty"] - n("PublicValue", True),
                "live_grind + FoldChallengeWork runs of the plan - GrindingNonce events": counts["live_grind"] + fold_work - n("GrindingNonce"),
                "preview_nonce_word - preview_new_with_seed": counts["preview_nonce_word"] - counts["preview_new_with_seed"],
                "preview_grind - preview_new_with_seed": counts["preview_grind"] - counts["preview_new_with_seed"],
                "counters": len(counts)}
    fact("R3", "run", "the ten site counters of the instrumented prover agree with the transcript event log: one live "
                      "channel, one absorb per logged message, one nonce word and one grind per preview",
         {"live_channel_new": 1, "send_padded - ProofAtoms events": 0, "length_word - ProofLength events": 0,
          "send_nonce - FoldResponseNonce events": 0, "commit_empty - FoldResponseNonce events": 0,
          "public_nonempty - PublicValue events with bytes": 0, "live_grind + FoldChallengeWork runs of the plan - GrindingNonce events": 0,
          "preview_nonce_word - preview_new_with_seed": 0, "preview_grind - preview_new_with_seed": 0, "counters": 10},
         probe_vs_events, (probe_log, plan_log),
         [("an unlogged public absorb", lambda s: (s[0].replace("absorb_probe\tpublic_nonempty\t40", "absorb_probe\tpublic_nonempty\t41"), s[1])),
          ("a second live channel", lambda s: (s[0].replace("absorb_probe\tlive_channel_new\t1", "absorb_probe\tlive_channel_new\t2"), s[1])),
          ("two grinds in one preview", lambda s: (s[0].replace("absorb_probe\tpreview_grind\t7", "absorb_probe\tpreview_grind\t8"), s[1])),
          ("a live proof of work outside the plan", lambda s: (s[0].replace("absorb_probe\tlive_grind\t498", "absorb_probe\tlive_grind\t499"), s[1]))])

    bound_proof = proof_number(md, r"\*\*Prover-message absorbs on the live channel: at most ([\d,]+)\.\*\*")
    c1_tsv = (OFF / "completeness-v2" / "planner" / "L4x1_L5x1.1_Tx1.tsv").read_text()
    fact("R4", "run", "proof_bound_bytes: the pristine code's expanded_schedule_proof_bound for the published row, and "
                      "the C1 plan TSV, both give the proof's figure",
         (bound_proof, bound_proof),
         lambda s: (int(plan_scalar(s[0], "published_expanded_schedule_proof_bound")), int(tsv_rows(s[1])[1]["proof_bound_bytes"])),
         (plan_log, c1_tsv),
         [("the code prints a larger bound", lambda s: (s[0].replace("proof_bound=75163", "proof_bound=75164"), s[1])),
          ("the C1 TSV has another bound", lambda s: (s[0], s[1].replace("proof_bound_bytes\t75163", "proof_bound_bytes\t80000")))])

    def prover_messages(log):
        counts = probe(log)
        messages = counts["send_padded"] + counts["length_word"] + counts["send_nonce"] + counts["live_grind"]
        return messages, int(log_scalar(log, "proof_len_bytes"))
    real_messages = fact(
        "R5", "run", "prover-message absorbs of the live channel are at most the proof length (measured pair), so at "
        "most one per proof byte",
        True, lambda log: prover_messages(log)[0] <= prover_messages(log)[1], probe_log,
        [text_mut("more absorbs than proof bytes", "absorb_probe\tsend_padded\t503", "absorb_probe\tsend_padded\t90503")])
    del real_messages
    fact("R6", "run", "the measured proof length is within proof_bound_bytes",
         bound_proof, lambda log: int(log_scalar(log, "proof_len_bytes")), pristine_log,
         [text_mut("a proof longer than the bound", "proof_len_bytes=70776", "proof_len_bytes=75164")], relation="le")

    kept_proof = proof_number(md, r"\*\*Empty absorbs of `FoldWork::commit`: (\d+)\.\*\*")
    fact("R7", "run", "kept attempts per transcript: FoldResponse runs of the plan, fold-response nonces in the event "
                      "log, and executions of the commit absorb",
         (kept_proof, kept_proof, kept_proof),
         lambda s: (sum(1 for r in plan_runs(s[0]) if r[2] == "FoldResponse"),
                    sum(1 for r in events(s[1], "prover") if r["kind"] == "FoldResponseNonce"), probe(s[1])["commit_empty"]),
         (plan_log, probe_log),
         [("an eighth fold level in the plan", lambda s: (s[0] + "519\tFoldResponse { level: 7 }\tkind=FoldResponse\tmult=1\tgrind_bits=0\tnonce_bits=12\tloss=0\n", s[1])),
          ("two commits at one level", lambda s: (s[0], s[1].replace("absorb_probe\tcommit_empty\t7", "absorb_probe\tcommit_empty\t8")))])

    numbers = {
        "bind_instance": proof_number(md, r"bind_instance (\d+);"),
        "root digest": proof_number(md, r"root commitment digest (\d+) and root point \d+"),
        "root point": proof_number(md, r"root commitment digest \d+ and root point (\d+)"),
        "group point": proof_number(md, r"scalar-openings record per fold level, (\d+) \+ \d+"),
        "openings": proof_number(md, r"scalar-openings record per fold level, \d+ \+ (\d+)"),
        "eor prefix": proof_number(md, r"an EOR prefix per fold level and at T, (\d+)"),
        "terminal": proof_number(md, r"the terminal point and opening, (\d+)"),
        "sumcheck claims": proof_number(md, r"plus the terminal EOR, (\d+);"),
        "stage3 slot": proof_number(md, r"Stage 3 setup record of an offloaded fold, at most (\d+)"),
    }
    public_proof = proof_number(md, r"\*\*Public absorbs: at most (\d+)\.\*\*")
    per_level_proof = proof_number(md, r"one claim per sum-check, at most (\d+) per fold level")

    def shape(log):
        levels = sum(1 for r in plan_runs(log) if r[2] == "FoldResponse") - 1
        return levels, int(re.search(r"layout groups=(\d+)", log).group(1)), int(re.search(r"total_polys=(\d+)", log).group(1))
    levels, groups, polys = fact(
        "R8", "run", "shape of the published 30-variable row in pristine code: 6 fold levels before T, one claim "
        "group, one polynomial", (6, 1, 1), shape, plan_log,
        [text_mut("two claim groups", "layout groups=1", "layout groups=2"),
         ("a seventh fold level", lambda log: log + "519\tFoldResponse { level: 7 }\tkind=FoldResponse\tmult=1\tgrind_bits=0\tnonce_bits=12\tloss=0\n")])

    def public_bound(inputs):
        n_levels, n_groups, per_level = inputs
        parts = {"bind_instance": 1, "root digest": n_groups, "root point": n_groups, "group point": n_levels * n_groups,
                 "openings": n_levels, "eor prefix": n_levels + 1, "terminal": 2,
                 "sumcheck claims": n_levels * per_level + 1, "stage3 slot": n_levels}
        return parts, sum(parts.values())
    public_real = fact("R9", "exact", "the nine public-absorb bounds of step 4 and their sum, recomputed from the site structure "
                        "(A7, A10, A13) and the plan's shape (R8)",
         (numbers, public_proof), public_bound, (levels, groups, per_level_proof),
         [("a seventh fold level", lambda s: (7, s[1], s[2])), ("two claim groups", lambda s: (s[0], 2, s[2])),
          ("eight sum-checks per level", lambda s: (s[0], s[1], 8))])

    family_of = {"bind_instance": "INSTANCE", "root": "ROOT_STATEMENT", "fold binding": "FOLD_BINDING",
                 "eor prefix": "EXTENSION_OPENING_REDUCTION", "sumcheck claims": "SUMCHECK", "stage3 slot": "STAGE3"}

    def public_by_family(inputs):
        log, family = inputs
        rows = [r for r in events(log, "prover") if r["kind"] == "PublicValue" and r["bytes"] > 0]
        known = {family[name] for name in family_of.values()}
        stray = sorted({r["family"] for r in rows} - known)
        out = {name: sum(1 for r in rows if r["family"] == family[const]) for name, const in family_of.items()}
        out["other families"] = stray
        out["max sumcheck claims at one level"] = max(sum(1 for r in rows if r["family"] == family["SUMCHECK"] and r["level"] == lv) for lv in range(7))
        out["max fold-binding absorbs at one fold level"] = max(sum(1 for r in rows if r["family"] == family["FOLD_BINDING"] and r["level"] == lv) for lv in range(6))
        out["fold-binding absorbs at T"] = sum(1 for r in rows if r["family"] == family["FOLD_BINDING"] and r["level"] == 6)
        out["eor prefixes at one level, max"] = max(sum(1 for r in rows if r["family"] == family["EXTENSION_OPENING_REDUCTION"] and r["level"] == lv) for lv in range(7))
        out["total"] = len(rows)
        return out
    measured = public_by_family((pristine_log, fam))
    bounds = {"bind_instance": numbers["bind_instance"], "root": numbers["root digest"] + numbers["root point"],
              "fold binding": numbers["group point"] + numbers["openings"] + numbers["terminal"],
              "eor prefix": numbers["eor prefix"], "sumcheck claims": numbers["sumcheck claims"],
              "stage3 slot": numbers["stage3 slot"], "max sumcheck claims at one level": per_level_proof,
              "max fold-binding absorbs at one fold level": 2, "fold-binding absorbs at T": numbers["terminal"],
              "eor prefixes at one level, max": 1, "total": public_proof}
    print(f"     measured public absorbs of one real transcript, by site family: {measured}")

    def within(inputs):
        got = public_by_family(inputs)
        return sorted(name for name, bound in bounds.items() if got[name] > bound) + [f"family {f}" for f in got["other families"]]
    extra_sumcheck = "\n".join(f"[prover] {9000 + i}\tPublicValue\tfamily=1\tinvocation=9\tlevel=4\tstage=0\tround=0\tgroup=0\tdetail=1\tatoms=4\tbytes=16\tchallenge_bytes=0" for i in range(3))
    fact("R10", "run", "in the real transcript every public-absorb count is within its bound of step 4, per site "
                       "family, per level where the bound is per level, and in total; no other family absorbs publicly",
         [], within, (pristine_log, fam),
         [("three more sum-check claims at level 4 (8 > 7)", lambda s: (renumber(s[0], extra_sumcheck), s[1])),
          ("a public absorb of an unlisted family", lambda s: (s[0].replace("[prover] 3\tPublicValue\tfamily=9", "[prover] 3\tPublicValue\tfamily=6", 1).replace(
              "family=6\tinvocation=0\tlevel=0\tstage=2", "family=10\tinvocation=0\tlevel=0\tstage=2", 1), s[1])),
          ("the instance family renumbered so that the sum-check family is the instance", lambda s: (s[0], {**s[1], "SUMCHECK": 13, "INSTANCE": 1}))])

    def nonce_bits(inputs):
        text, log = inputs
        const = int(re.search(r"pub const FOLD_RESPONSE_NONCE_BITS: u8 = (\d+);", code(text)).group(1))
        attempts = R.squash(re.search(r"pub const FOLD_RESPONSE_ATTEMPTS: u32 = ([^;]+);", code(text)).group(1))
        in_plan = {r[5] for r in plan_runs(log) if r[2] == "FoldResponse"}
        return const, attempts, sorted(in_plan)
    fact("R11", "read", "a fold-response nonce has 12 bits, so a stage has at most 2^12 = 4,096 candidate nonces "
                        "(constant, and every FoldResponse run of the plan)",
         (12, "1 << FOLD_RESPONSE_NONCE_BITS", [12]), nonce_bits, (tree["crates/akita-params/src/transcript_grinding.rs"], plan_log),
         [("13-bit nonces", lambda s: (s[0].replace("FOLD_RESPONSE_NONCE_BITS: u8 = 12;", "FOLD_RESPONSE_NONCE_BITS: u8 = 13;"), s[1])),
          ("a plan run with a 13-bit nonce", lambda s: (s[0], s[1].replace("FoldResponse { level: 3 }\tkind=FoldResponse\tmult=1\tgrind_bits=0\tnonce_bits=12", "FoldResponse { level: 3 }\tkind=FoldResponse\tmult=1\tgrind_bits=0\tnonce_bits=13")))])

    attempts_proof = proof_number(md, r"N_d ≤ 256·[\d,]+ \+ 5·([\d,]+) = ")
    per_transcript_proof = proof_number(md, r"N_d ≤ 256·([\d,]+) \+ 5·")
    total_proof = proof_number(md, r"N_d ≤ 256·[\d,]+ \+ 5·[\d,]+ = ([\d,]+)")
    ext = external_sources()

    def total(inputs):
        log, text, n_public, sources, n_preview = inputs
        n_root = 256
        n_levels = sum(1 for r in plan_runs(log) if r[2] == "FoldResponse") - 1
        kept = n_levels + 1
        tries = 1 << int(re.search(r"pub const FOLD_RESPONSE_NONCE_BITS: u8 = (\d+);", code(text)).group(1))
        attempts = n_root * (1 + n_levels * tries)
        per_transcript = (1 + creation_absorbs(sources)) + int(plan_scalar(log, "published_expanded_schedule_proof_bound")) + kept + n_public
        return attempts, per_transcript, n_root * per_transcript + n_preview * attempts
    preview_proof = proof_number(md, r"\*\*Previews: (\d+) per fold attempt")
    fact("R12", "exact", "N_d of Lemma 1.2 recomputed from extracted values only: creation steps (A17), the code's proof "
                         "bound (R4), the plan's fold levels (R8), the nonce width (R11), the public bound (R9), the "
                         "preview steps (A16). The one input that is not code is P_256's 256 root phases",
         (attempts_proof, per_transcript_proof, total_proof), total,
         (plan_log, tree["crates/akita-params/src/transcript_grinding.rs"], public_real[1], ext, preview_real),
         [("the code prints a larger proof bound", lambda s: (s[0].replace("proof_bound=75163", "proof_bound=75164"), *s[1:])),
          ("13-bit nonces", lambda s: (s[0], s[1].replace("FOLD_RESPONSE_NONCE_BITS: u8 = 12;", "FOLD_RESPONSE_NONCE_BITS: u8 = 13;"), *s[2:])),
          ("a 74th public absorb", lambda s: (s[0], s[1], 74, s[3], s[4])),
          ("six steps per preview", lambda s: (*s[:4], 6)),
          ("init absorbs twice", lambda s: (s[0], s[1], s[2], {**s[3], "spongefish:src/duplex_sponge.rs": replace_once(
              s[3]["spongefish:src/duplex_sponge.rs"], "        sponge.absorb(P::U::encode_bytes(session_id).as_ref());\n        sponge\n",
              "        sponge.absorb(P::U::encode_bytes(session_id).as_ref());\n        sponge.absorb(&[]);\n        sponge\n")}, s[4]))])

    def measured_steps(inputs):
        log, sources = inputs
        counts = probe(log)
        create = 1 + creation_absorbs(sources)
        live = (create * counts["live_channel_new"] + counts["send_padded"] + counts["length_word"] + counts["send_nonce"]
                + counts["live_grind"] + counts["commit_empty"] + counts["public_nonempty"])
        previews = counts["preview_new_with_seed"]
        preview_steps = create * previews + counts["preview_nonce_word"] + counts["preview_grind"]
        return live, previews, preview_steps
    live, previews, preview_steps = measured_steps((probe_log, ext))
    print(f"     measured digest steps of one real transcript: {live} live, and {preview_steps} on {previews} previews")
    fact("R13", "run", "measured digest steps of one real prove: the live transcript is within the per-transcript bound, "
                       "and the previews take at most 5 steps each",
         True, lambda s: measured_steps(s)[0] <= per_transcript_proof and measured_steps(s)[2] <= preview_proof * measured_steps(s)[1], (probe_log, ext),
         [("80,000 padded messages", lambda s: (s[0].replace("absorb_probe\tsend_padded\t503", "absorb_probe\tsend_padded\t80503"), s[1])),
          ("three grinds per preview", lambda s: (s[0].replace("absorb_probe\tpreview_grind\t7", "absorb_probe\tpreview_grind\t21"), s[1]))])


def renumber(log, extra_prover_lines):
    """Insert extra prover event lines after the last prover event and renumber the prover events."""
    lines, out, index = log.splitlines(), [], 0
    last = max(i for i, line in enumerate(lines) if line.startswith("[prover] ") and "\t" in line)
    lines[last + 1:last + 1] = extra_prover_lines.splitlines()
    for line in lines:
        if line.startswith("[prover] ") and "\t" in line:
            line = f"[prover] {index}\t" + line.split("\t", 1)[1]
            index += 1
        out.append(line)
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------------------------------------------
# Part 3. K5 and K2: no field challenge before fold 0's nonce
# ---------------------------------------------------------------------------------------------------------------

def part3(tree, md):
    print("\n## 3. K5 (and the part of K2 it uses): M_0 = 0 at C1")
    plan_log = (RUNS / "plan_dump_pristine.log").read_text()
    pristine_log = (RUNS / "events_all_pristine_nv30.log").read_text()
    m0_proof = proof_number(md, r"\*\*At C1, M_0 = (\d+)\*\*")

    def first_entries(log):
        rows = plan_runs(log)
        first_fold = next(i for i, r in enumerate(rows) if r[2] == "FoldResponse")
        return rows[0][1], rows[0][2], sum(r[3] for r in rows[:first_fold])
    fact("K5a", "run", "the plan that pristine code derives for the published 30-variable row starts with FoldResponse "
                       "at level 0: the number of expanded plan entries before fold 0's nonce is M_0",
         ("FoldResponse { level: 0 }", "FoldResponse", m0_proof), first_entries, plan_log,
         [("a claim-batch entry first", lambda log: shift_plan(log, "EvaluationBatch { level: 0 }\tkind=ProofOfWork\tmult=1\tgrind_bits=3\tnonce_bits=10\tloss=5")),
          ("an extension-opening run first", lambda log: shift_plan(log, "ExtensionOpeningPoint { level: 0 }\tkind=ProofOfWork\tmult=1\tgrind_bits=2\tnonce_bits=9\tloss=2"))])

    def plan_totals(log):
        rows = plan_runs(log)
        return (len(rows), sum(r[3] for r in rows), sum(1 for r in rows if r[2] == "ProofOfWork"),
                int(plan_scalar(log, "runs")), int(plan_scalar(log, "expanded_query_count")),
                int(plan_scalar(log, "proof_of_work_entries_total")), plan_scalar(log, "config_plan_equals_planner_plan"))
    sites_proof = proof_number(md, r"and the (\d+) once-only sites")
    fact("K5b", "run", "plan totals counted from the printed rows equal the totals the code prints: 519 runs, 1,715 "
                       "expanded entries, 498 once-only proof-of-work sites; the prover's plan equals the planner's",
         (519, 1715, sites_proof, 519, 1715, sites_proof, "true"), plan_totals, plan_log,
         [("one proof-of-work row removed", lambda log: "\n".join(line for line in log.splitlines() if not line.startswith("518\t")) + "\n"),
          text_mut("the two plan derivations differ", "config_plan_equals_planner_plan=true", "config_plan_equals_planner_plan=false")])

    def root_shape(log):
        return (re.search(r"layout groups=(\d+) total_polys=(\d+) requires_row_batch_challenge=(\w+)", log).groups(),
                re.search(r"root opening_method=(\w+)", log).group(1))
    fact("K5c", "run", "why the plan starts there: the root opens one polynomial in one group (no claim batch) with "
                       "subring coefficient packing (no extension-opening reduction)",
         (("1", "1", "false"), "SubringCoefficientPacking"), root_shape, plan_log,
         [text_mut("an evaluation-trace root", "root opening_method=SubringCoefficientPacking", "root opening_method=EvaluationTrace"),
          text_mut("two polynomials", "total_polys=1 requires_row_batch_challenge=false", "total_polys=2 requires_row_batch_challenge=true")])

    def setup_sites(log):
        return sorted({r[1] for r in plan_runs(log) if "Setup" in r[1] or "setup" in r[1]}), sorted({r[2] for r in plan_runs(log)})
    fact("K5c2", "run", "the plan the example derives (it passes no setup batch) has no setup-batch entry and four "
                        "kinds of entry. That the real prover runs under this plan is K5e and the verified run, not this fact",
         ([], ["FoldChallengeGroup", "FoldChallengeWork", "FoldResponse", "ProofOfWork"]), setup_sites, plan_log,
         [("a setup-batch run in the plan", lambda log: shift_plan(log, "SetupBatchCoefficients { level: 0 }\tkind=ProofOfWork\tmult=1\tgrind_bits=3\tnonce_bits=10\tloss=5"))])

    def before_first_nonce(log):
        out = []
        for role in ("prover", "verifier"):
            rows = events(log, role)
            first = next(i for i, r in enumerate(rows) if r["kind"] == "FoldResponseNonce")
            head = rows[:first]
            out.append((rows[first]["level"], sum(1 for r in head if r["kind"] in ("Challenge", "GrindingNonce", "GrindingCheck") or r["challenge_bytes"] > 0),
                        [r["kind"] for r in head]))
        return out
    fact("K5d", "run", "in a real 30-variable prove and verify, no challenge and no proof of work is logged before "
                       "fold 0's nonce, on either side: M_0 challenge messages",
         [(0, m0_proof, ["PublicValue", "PublicValue", "PublicValue", "PublicValue", "ProofAtoms"])] * 2, before_first_nonce, pristine_log,
         [("a challenge before the L0 nonce on the prover side", lambda log: log.replace(
             "[prover] 4\tProofAtoms\tfamily=8\tinvocation=0\tlevel=0\tstage=0\tround=0\tgroup=0\tdetail=64\tatoms=64\tbytes=256\tchallenge_bytes=0",
             "[prover] 4\tChallenge\tfamily=2\tinvocation=0\tlevel=0\tstage=0\tround=0\tgroup=0\tdetail=0\tatoms=0\tbytes=0\tchallenge_bytes=64", 1)),
          ("a squeeze logged under another kind on the verifier side", lambda log: log.replace(
              "[verifier] 3\tPublicValue\tfamily=9\tinvocation=0\tlevel=0\tstage=2\tround=0\tgroup=0\tdetail=0\tatoms=4\tbytes=16\tchallenge_bytes=0",
              "[verifier] 3\tPublicValue\tfamily=9\tinvocation=0\tlevel=0\tstage=2\tround=0\tgroup=0\tdetail=0\tatoms=4\tbytes=16\tchallenge_bytes=8", 1))])

    def plan_against_events(logs):
        plan, log = logs
        rows, ev = plan_runs(plan), events(log, "prover")
        kinds = {kind: sum(1 for r in rows if r[2] == kind) for kind in ("ProofOfWork", "FoldResponse", "FoldChallengeWork", "FoldChallengeGroup")}
        count = {kind: sum(1 for r in ev if r["kind"] == kind) for kind in ("Challenge", "GrindingNonce", "GrindingCheck", "FoldResponseNonce")}
        return (count["GrindingNonce"] - kinds["ProofOfWork"] - kinds["FoldChallengeWork"], count["Challenge"] - kinds["ProofOfWork"] - kinds["FoldChallengeGroup"],
                count["FoldResponseNonce"] - kinds["FoldResponse"], count["GrindingCheck"] - count["GrindingNonce"])
    fact("K5e", "run", "the real transcript consumes the plan: one proof of work per ProofOfWork and FoldChallengeWork "
                       "run, one challenge message per ProofOfWork and FoldChallengeGroup run, one nonce per FoldResponse run",
         (0, 0, 0, 0), plan_against_events, (plan_log, pristine_log),
         [("a challenge message with no plan entry", lambda s: (s[0], renumber(s[1], "[prover] 9000\tChallenge\tfamily=2\tinvocation=0\tlevel=0\tstage=0\tround=0\tgroup=0\tdetail=0\tatoms=0\tbytes=0\tchallenge_bytes=64")))])

    plan_rs = "crates/akita-params/src/transcript_grinding/plan.rs"

    def builder_order(text):
        derive = fn_body(text, "derive_transcript_grinding_plan_from_public_shape")
        first_call = derive.index("append_nonterminal(")
        closure_end = derive.index("};", derive.index("let mut sink = |run|")) + 2
        before = ordered(derive[closure_end:first_call], {"push": r"\.push\(", "append": r"\bappend_\w+\(", "fold_queries": r"fold_queries\("})
        level = call_args(derive, derive.index("(", first_call))[3]
        body = fn_body(text, "append_nonterminal")
        sequence = ordered(body, {"append_eor": r"\bappend_eor\(", "append_claim_batch": r"\bappend_claim_batch\(",
                                  "push fold_response": r"sink\.push\(GrindingRun::fold_response\(level\)\)", "push other": r"sink\.push\((?!GrindingRun::fold_response)",
                                  "fold_queries": r"sink\.fold_queries\("})
        eor_guard = re.search(r"if opening_method\.requires_extension_opening_reduction\(extension_degree\) \{ append_eor\(", R.squash(body)) is not None
        claim = R.squash(fn_body(text, "append_claim_batch"))
        return (R.squash(re.search(r"let mut runs = ([^;]+);", derive).group(1)), before, level,
                sequence[:sequence.index("fold_queries") + 1], eor_guard,
                claim.startswith("{ if layout.requires_row_batch_challenge() { sink.push(") and claim.count("sink.push(") == 1)
    fact("K5f", "read", "the plan builder: an empty run list, nothing appended before level 0, and within a nonterminal "
                        "level the guarded extension-opening run, the claim batch (pushed only under "
                        "requires_row_batch_challenge), then FoldResponse",
         ("Vec::new()", [], "0", ["append_eor", "append_claim_batch", "push fold_response", "fold_queries"], True, True),
         builder_order, tree[plan_rs],
         [text_mut("a proof-of-work run pushed before level 0", "    let mut predecessor_rounds = append_nonterminal(",
                   "    sink.push(GrindingRun::proof_of_work(site, 1, challenge_order)?)?;\n    let mut predecessor_rounds = append_nonterminal("),
          text_mut("the extension-opening run appended unconditionally",
                   "    if opening_method.requires_extension_opening_reduction(extension_degree) {\n        append_eor(sink, challenge_order, extension_degree, level, layout)?;\n    }\n",
                   "    append_eor(sink, challenge_order, extension_degree, level, layout)?;\n"),
          text_mut("the claim batch pushed unconditionally", "    if layout.requires_row_batch_challenge() {\n        sink.push(GrindingRun::proof_of_work(\n            site,",
                   "    sink.push(GrindingRun::proof_of_work(site, 1, challenge_order)?)?;\n    if layout.requires_row_batch_challenge() {\n        sink.push(GrindingRun::proof_of_work(\n            site,"),
          text_mut("FoldResponse pushed after the fold queries", "    sink.push(GrindingRun::fold_response(level))?;\n    sink.fold_queries(level, params, layout)?;",
                   "    sink.fold_queries(level, params, layout)?;\n    sink.push(GrindingRun::fold_response(level))?;")])

    def plan_lines(text):
        blanked = code(text)

        def line(fn_name, pattern):
            f = R.fn_named(blanked, fn_name)
            hits = [text.count("\n", 0, f.start + m.start()) + 1 for m in re.finditer(pattern, text[f.start:f.end])]
            if len(hits) != 1:
                raise LookupError(f"{pattern} occurs {len(hits)} times in {fn_name}")
            return hits[0]
        derive = "derive_transcript_grinding_plan_from_public_shape"
        return {"schedule validated": line(derive, r"schedule\.validate_nonterminal_opening_execution\(claim_extension_degree\)\?;"),
                "empty run list": line(derive, r"let mut runs = Vec::new\(\);"),
                "level 0 appended": line(derive, r"let mut predecessor_rounds = append_nonterminal\("),
                "extension-opening guard": line("append_nonterminal", r"if opening_method\.requires_extension_opening_reduction\(extension_degree\) \{"),
                "FoldResponse pushed": line("append_nonterminal", r"sink\.push\(GrindingRun::fold_response\(level\)\)\?;"),
                "claim-batch guard": line("append_claim_batch", r"if layout\.requires_row_batch_challenge\(\) \{")}
    fact("K5f2", "read", "the statements K5 cites sit at the cited lines of plan.rs: 101, 104, 131, 203, 214 and 492 "
                         "(within the cited 484-501)",
         {"schedule validated": 101, "empty run list": 104, "level 0 appended": 131, "extension-opening guard": 203,
          "FoldResponse pushed": 214, "claim-batch guard": 492}, plan_lines, tree[plan_rs],
         [("one line inserted at the top of plan.rs", lambda text: "\n" + text)])

    def guards(sources):
        precommitted, layout = sources
        return (R.squash(fn_body(precommitted, "requires_extension_opening_reduction")), R.squash(fn_body(layout, "requires_row_batch_challenge")))
    fact("K5g", "read", "the two guards: an extension-opening reduction only for the evaluation trace with extension "
                        "degree above 1; a row-batch challenge only for more than one polynomial",
         ("{ matches!(self, Self::EvaluationTrace) && extension_degree > 1 }", "{ self.num_total_polynomials() > 1 }"), guards,
         (tree["crates/akita-params/src/layout/params/precommitted.rs"], tree["crates/akita-params/src/layout/opening_layout.rs"]),
         [("the reduction also for coefficient packing", lambda s: (replace_once(s[0], "matches!(self, Self::EvaluationTrace) && extension_degree > 1", "extension_degree > 1"), s[1])),
          ("a batch challenge for one polynomial", lambda s: (s[0], replace_once(s[1], "self.num_total_polynomials() > 1", "self.num_total_polynomials() > 0")))])

    draw_names = {"ext_challenge", "ext_challenges", "challenge_vector", "challenge_scalar", "challenge_powers",
                  "verifier_message", "verifier_messages", "verifier_messages_vec"}

    def draw_sites(t):
        out = call_sites(t, draw_names)
        stream = code(t["crates/akita-transcript/src/proof_stream.rs"])
        ext = R.fn_named(stream, "ext_challenges")
        out["ext_challenges draws by"] = [n for _, n in R.calls(ext.body, {"challenges", "challenge_vector", "verifier_message_as", "challenge_message"})]
        return out
    fact("K2a", "read", "field challenges are drawn through one chain: FieldTranscript::challenge_vector is called only by "
                        "ProofChannel::challenges, which ext_challenges calls; ext_challenges is called only by "
                        "grinded_ext_challenges and by ext_challenge, which has no production caller",
         {"akita-transcript/src/proof_stream/channel.rs:95": ("challenge_vector", "challenges"),
          "akita-transcript/src/proof_stream/channel.rs:139": ("challenge_vector", "challenges"),
          "akita-transcript/src/proof_stream.rs:844": ("ext_challenges", "ext_challenge"),
          "akita-types/src/transcript_grinding/replay.rs:218": ("ext_challenges", "grinded_ext_challenges"),
          "ext_challenges draws by": ["challenges"]},
         draw_sites, tree,
         [("a raw field challenge in the prover before the root loop", tree_edit(
             "crates/akita-prover/src/opening.rs", "        Ok(())\n", "        let _ = akita_transcript::ext_challenges::<E, _>(grinding.state_mut(), site, 1)?;\n        Ok(())\n")),
          ("a direct codec draw in akita-types", tree_append("crates/akita-types/src/eor_sites.rs", "\nfn raw<E: ChallengeCodec>(s: &mut ProverChannel) { let _ = FieldTranscript::<E>::challenge_vector(s, 1); }\n"))])

    def challenges_method_sites(t):
        """Calls of a method named `challenges` with a turbofish or a length argument, the ProofChannel form."""
        out = []
        for rel in sorted(t):
            if not production(rel):
                continue
            blanked = code(t[rel])
            for m in re.finditer(r"\.\s*challenges\s*(::\s*<[^;{}()]*?>)?\s*\(\s*([^)]*)\)", blanked):
                if m.group(1) or m.group(2).strip():
                    out.append(key_of(rel, R.line_of(blanked, m.start())))
        return out
    fact("K2b", "read", "ProofChannel::challenges (the only method named `challenges` called with an argument or a "
                        "type parameter) is called at one site, inside ext_challenges",
         ["akita-transcript/src/proof_stream.rs:831"], challenges_method_sites, tree,
         [("a direct channel draw in the prover", tree_edit(
             "crates/akita-prover/src/opening.rs", "        Ok(())\n", "        let _ = grinding.state_mut().challenges::<E>(1)?;\n        Ok(())\n"))])

    replay = "crates/akita-types/src/transcript_grinding/replay.rs"

    def consumes_entry(text):
        grinded = ordered(fn_body(text, "grinded_ext_challenges"), {"grind_query": r"self\.grind_query\(site\)\?", "ext_challenges": r"\bext_challenges\b"})
        next_entry = R.squash(fn_body(text, "next_entry"))
        refuses = re.search(r"if entry\.site != site \|\| site\.kind\(\) != kind \{ return Err\(", next_entry) is not None
        takes = "cursor.next().ok_or_else(" in next_entry
        callers = sorted({enclosing for _, (_, enclosing) in call_sites({"crates/x/src/replay.rs": text}, {"next_entry"}).items()})
        return grinded, refuses, takes, callers
    fact("K2c", "read", "grinded_ext_challenges consumes a plan entry (grind_query) before it draws, and next_entry "
                        "refuses a site or kind other than the next plan entry's",
         (["grind_query", "ext_challenges"], True, True, ["commit_fold_response_inner", "grind_query_inner", "proof_of_work", "read_fold_response_inner"]),
         consumes_entry, tree[replay],
         [text_mut("the draw precedes the plan entry", "        self.grind_query(site)?;\n        let result = ext_challenges::<E, _>(self.state_mut(), site.site_id(u32::default()), count);",
                   "        let result = ext_challenges::<E, _>(self.state_mut(), site.site_id(u32::default()), count);\n        self.grind_query(site)?;"),
          text_mut("next_entry accepts any site", "    if entry.site != site || site.kind() != kind {", "    if false {")])


def shift_plan(log, first_row):
    """Insert a row at index 0 of the plan dump and renumber the rows."""
    out, index = [], 0
    for line in log.splitlines():
        if re.match(r"\d+\t.*\tkind=", line):
            if index == 0:
                out.append(f"0\t{first_row}")
                index = 1
            line = f"{index}\t" + line.split("\t", 1)[1]
            index += 1
        out.append(line)
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------------------------------------------
# Part 4. The gamma placement of (125')
# ---------------------------------------------------------------------------------------------------------------

def part4(tree):
    print("\n## 4. W2: gamma in the Stage 2 oracle and claim, (125')")
    rel = "crates/akita-verifier/src/stages/stage2.rs"

    def oracle(text):
        blanked = code(text)
        f = R.enclosing_fn(fns_of(blanked), blanked.index("let virtual_oracle"))
        body = f.body
        final = body.rindex("Ok(")
        terms = top_level_terms(call_args(body, body.index("(", final))[0])
        virtual = R.squash(body[body.index("let virtual_oracle"):final])
        tail = re.search(r"let eq_val = ([^;]+); (.+?) \};$", virtual)
        relation = R.squash(re.search(r"let relation_oracle =([^;]+);", body).group(1))
        zero_gamma = R.squash(re.search(r"if self\.batching_coeff\.is_zero\(\) \{(.+?)\}", body, re.S).group(1))
        outside = [term for term in terms[1:] if "batching_coeff" in term] + (["relation_oracle"] if "batching_coeff" in relation else [])
        return {"terms": terms, "eq": tail.group(1), "virtual": tail.group(2), "relation": relation,
                "gamma = 0 branch": zero_gamma, "gamma elsewhere": outside}
    fact("W2a", "read", "the verifier's Stage 2 oracle is gamma * eq~(r_v, x) w (w + 1) + relation + trace + physical-L2, "
                        "with gamma (batching_coeff) in the first term only",
         {"terms": ["self.batching_coeff * virtual_oracle", "relation_oracle", "trace_oracle", "physical_l2_oracle"],
          "eq": "EqPolynomial::mle(&self.stage1_point, challenges)?", "virtual": "eq_val * w_eval * (w_eval + E::one())",
          "relation": "w_eval * (relation_weight + coefficient_packing_weight) + compression_oracle",
          "gamma = 0 branch": "return Ok(relation_oracle + trace_oracle + physical_l2_oracle);", "gamma elsewhere": []},
         oracle, tree[rel],
         [text_mut("gamma multiplies the relation oracle too", "        Ok(self.batching_coeff * virtual_oracle\n            + relation_oracle",
                   "        Ok(self.batching_coeff * (virtual_oracle\n            + relation_oracle)"),
          text_mut("gamma inside the relation oracle", "            w_eval * (relation_weight + coefficient_packing_weight) + compression_oracle;",
                   "            w_eval * (relation_weight + coefficient_packing_weight) + self.batching_coeff * compression_oracle;"),
          text_mut("w (w - 1) in place of w (w + 1)", "            eq_val * w_eval * (w_eval + E::one())", "            eq_val * w_eval * (w_eval - E::one())")])

    def compression(text):
        body = fn_body(text, "evaluate_compression_oracle")
        arms = [R.squash(arm) for arm in re.findall(r"Ok\(witness_evaluation \* relation_weight(.+?)\)\s*\}", body, re.S)]
        weights = sorted(set(R.squash(w) for w in re.findall(r"let binary_weight =([^;]+);", body)))
        return arms, weights, "batching_coeff" in body, "Stage2CompressionOracle::Raw => Ok(E::zero())" in R.squash(body)
    binary = "+ *binary_batching * binary_weight * witness_evaluation * (witness_evaluation + E::one())"
    fact("W2b", "read", "the compression oracle adds zeta_bin * eq~_Ibin(r_v, x) w (w + 1) with no gamma, in both of its "
                        "nonzero arms",
         ([binary, binary], ["support.evaluate_restricted_equality_at_point(stage1_point, point)?"], False, True),
         compression, tree[rel],
         [text_mut("gamma on the binary term", "                + *binary_batching\n                    * binary_weight", "                + *binary_batching * batching_coeff\n                    * binary_weight"),
          text_mut("the binary term dropped in one arm", "            Ok(witness_evaluation * relation_weight\n                + *binary_batching\n                    * binary_weight\n                    * witness_evaluation\n                    * (witness_evaluation + E::one()))\n        }\n        Stage2CompressionOracle::ReducedEvaluation",
                   "            Ok(witness_evaluation * relation_weight)\n        }\n        Stage2CompressionOracle::ReducedEvaluation")])

    def claim(text):
        blanked = code(text)
        return top_level_terms(R.squash(re.search(r"let input_claim =([^;]+);", blanked).group(1)))
    fact("W2c", "read", "the Stage 2 input claim is gamma * s_claim + relation claim + opening claim + physical-L2 claim",
         ["stage1.batching_coeff * stage1.range_image_evaluation", "relation_claim", "opening_semantics.opening_claim()", "stage1.physical_l2_claim"],
         claim, tree[rel],
         [text_mut("gamma on the relation claim", "        + relation_claim\n", "        + stage1.batching_coeff * relation_claim\n")])


# ---------------------------------------------------------------------------------------------------------------
# Part 5. K4: preview, grind and commit
# ---------------------------------------------------------------------------------------------------------------

def part5(tree, primitives):
    print("\n## 5. K4: FoldPreview, grind, commit, and the attempt order")
    stream = "crates/akita-transcript/src/proof_stream.rs"
    replay = "crates/akita-types/src/transcript_grinding/replay.rs"
    absorbing = r"\b(" + "|".join(sorted(primitives - {"absorb"})) + r")\s*\("

    def methods(text, impl_header):
        blanked = code(text)
        start = blanked.index(impl_header)
        end = R.match_brace(blanked, blanked.index("{", start))
        return {f.name: f for f in fns_of(blanked) if start < f.start < end and f.body_start is not None}

    def preview_new(text):
        body = methods(text, "impl FoldPreview")["new"].body
        return (ordered(body, {"construct": r"ProverChannel::new_with_seed\(", "copy sponge": r"detached\.duplex_sponge_state\s*=\s*state\.duplex_sponge_state\.clone\(\)",
                               "other write to detached": r"detached\.(?!duplex_sponge_state\b)\w+\s*=[^=]", "absorb": absorbing}),
                args_of(body, r"\.public_message_as\("))
    fact("K4a", "read", "FoldPreview::new builds a fresh channel, copies the live sponge and nothing else into it, then "
                        "absorbs the candidate nonce's word once",
         (["construct", "copy sponge", "absorb"], ["&NonceAtom::new(nonce)", "|nonce| nonce.word()"]), preview_new, tree[stream],
         [text_mut("a second field copied", "        detached.duplex_sponge_state = state.duplex_sponge_state.clone();\n",
                   "        detached.duplex_sponge_state = state.duplex_sponge_state.clone();\n        detached.narg_string = state.narg_string.clone();\n"),
          text_mut("the nonce absorbed before the sponge is copied", "        detached.duplex_sponge_state = state.duplex_sponge_state.clone();\n        let mut state = detached;\n        state.public_message_as(&NonceAtom::new(nonce), |nonce| nonce.word());",
                   "        detached.public_message_as(&NonceAtom::new(nonce), |nonce| nonce.word());\n        detached.duplex_sponge_state = state.duplex_sponge_state.clone();\n        let mut state = detached;"),
          text_mut("the sponge not copied", "        detached.duplex_sponge_state = state.duplex_sponge_state.clone();\n", "")])

    def preview_grind(text):
        body = methods(text, "impl FoldPreview")["grind"].body
        return (ordered(body, {"fingerprint": r"let start = sponge_fingerprint\(&self\.state\.duplex_sponge_state\);",
                               "grind": r"jolt_transcript::ProverTranscript::grind\(&mut self\.state, bits\)",
                               "save sponge": r"sponge: self\.state\.duplex_sponge_state\.clone\(\)", "save argument": r"argument: self\.state\.narg_string\(\)\.to_vec\(\)"}),
                re.search(r"\bstart,", body) is not None)
    fact("K4b", "read", "FoldPreview::grind takes the start fingerprint of the preview's sponge (which already holds the "
                        "nonce word), then grinds, then saves the ground sponge and the argument bytes",
         (["fingerprint", "grind", "save sponge", "save argument"], True), preview_grind, tree[stream],
         [text_mut("the fingerprint taken after the grind",
                   "        let start = sponge_fingerprint(&self.state.duplex_sponge_state);\n        jolt_transcript::ProverTranscript::grind(&mut self.state, bits)\n            .map_err(|_| AkitaError::InvalidSetup(\"fold preview proof of work failed\".into()))?;",
                   "        jolt_transcript::ProverTranscript::grind(&mut self.state, bits)\n            .map_err(|_| AkitaError::InvalidSetup(\"fold preview proof of work failed\".into()))?;\n        let start = sponge_fingerprint(&self.state.duplex_sponge_state);")])

    def commit(text):
        body = methods(text, "impl FoldWork")["commit"].body
        return (ordered(body, {"compare with start": r"if sponge_fingerprint\(&state\.duplex_sponge_state\) != self\.start", "return error": r"return Err\(",
                               "absorb": absorbing, "install sponge": r"state\.duplex_sponge_state = self\.sponge\b",
                               "other write to state": r"state\.(?!duplex_sponge_state\b)\w+\s*=[^=]"}),
                args_of(body, r"state\.prover_message_with\("))
    fact("K4c", "read", "FoldWork::commit compares the live sponge's fingerprint with the preview's start and errors on "
                        "a difference, writes the preview's argument bytes with one empty absorb, then installs the preview's sponge",
         (["compare with start", "return error", "absorb", "install sponge"], ["&self.argument", "|_| [0u8; 0]", "|argument, out| out.extend_from_slice(argument)"]),
         commit, tree[stream],
         [text_mut("the preview's sponge not installed", "        state.duplex_sponge_state = self.sponge;\n", ""),
          text_mut("no fingerprint check", "        if sponge_fingerprint(&state.duplex_sponge_state) != self.start {", "        if false {"),
          text_mut("the sponge installed before the write", "        state.prover_message_with(\n            &self.argument,",
                   "        state.duplex_sponge_state = self.sponge.clone();\n        state.prover_message_with(\n            &self.argument,")])

    def commit_order(text):
        body = fn_body(text, "commit_fold_response_inner")
        order = ordered(body, {"plan entry FoldResponse": r"next_entry\(&mut self\.cursor, site, GrindingQueryKind::FoldResponse\)", "width check": r"value_fits\(counter, entry\.nonce_bits\)",
                               "send_nonce": r"send_nonce\(self\.state, counter\)", "proof_of_work": r"self\.proof_of_work\(", "commit": r"work\.commit\(state\)"})
        return order, args_of(body, r"self\.proof_of_work\(")
    fact("K4d", "read", "for the kept nonce the live channel takes the FoldResponse plan entry, checks the width, sends "
                        "the nonce, and only then commits the preview's work at the FoldChallengeWork entry",
         (["plan entry FoldResponse", "width check", "send_nonce", "proof_of_work", "commit"],
          ["GrindingSite::FoldChallengeWork { level: site.level(), }", "GrindingQueryKind::FoldChallengeWork", "|state, _bits| work.commit(state)"]),
         commit_order, tree[replay],
         [("the commit before the nonce is sent", lambda text: move_block(text, "        prover_context(self.state, fold_response_record(site, entry.nonce_bits));\n        send_nonce(self.state, counter);\n",
                                                                           "        self.proof_of_work(\n            GrindingSite::FoldChallengeWork {\n                level: site.level(),\n            },\n            GrindingQueryKind::FoldChallengeWork,\n            |state, _bits| work.commit(state),\n        )"))])

    def verifier_order(text):
        body = fn_body(text, "read_fold_response_inner")
        order = ordered(body, {"plan entry FoldResponse": r"next_entry\(&mut self\.cursor, site, GrindingQueryKind::FoldResponse\)", "receive_nonce": r"receive_nonce\(self\.state\)",
                               "width check": r"value_fits\(counter, entry\.nonce_bits\)", "proof of work": r"self\.grind_query_inner\("})
        return order, args_of(body, r"self\.grind_query_inner\(")[1]
    fact("K4e", "read", "the verifier absorbs the attempt nonce, checks its width, then checks the fold's proof of work",
         (["plan entry FoldResponse", "receive_nonce", "width check", "proof of work"], "GrindingQueryKind::FoldChallengeWork"), verifier_order, tree[replay],
         [text_mut("no width check", "        if !value_fits(counter, entry.nonce_bits) {\n            return Err(AkitaError::InvalidProof);\n        }\n        self.grind_query_inner(", "        self.grind_query_inner(")])

    def cited_lines(sources):
        ps, rp = sources

        def line(text, pattern):
            hits = [text.count("\n", 0, m.start()) + 1 for m in re.finditer(pattern, text)]
            if len(hits) != 1:
                raise LookupError(f"{pattern} occurs {len(hits)} times")
            return hits[0]
        return {"commit starts": line(ps, r"pub fn commit\(self, state: &mut ProverChannel\)"),
                "commit's empty absorb": line(ps, r"state\.prover_message_with\(\n\s*&self\.argument,"),
                "commit installs the sponge": line(ps, r"state\.duplex_sponge_state = self\.sponge;"),
                "FoldPreview::new starts": line(ps, r"pub fn new\(state: &ProverChannel, nonce: u32\) -> Self"),
                "copy of the sponge": line(ps, r"detached\.duplex_sponge_state = state\.duplex_sponge_state\.clone\(\);"),
                "nonce word absorb": line(ps, r"state\.public_message_as\(&NonceAtom::new\(nonce\)"),
                "FoldPreview::grind starts": line(ps, r"pub fn grind\(&mut self, bits: u32\) -> Result<\(\), AkitaError>"),
                "start fingerprint": line(ps, r"let start = sponge_fingerprint\(&self\.state\.duplex_sponge_state\);"),
                "live send_nonce": line(rp, r"send_nonce\(self\.state, counter\);"),
                "commit called": line(rp, r"\|state, _bits\| work\.commit\(state\),")}
    fact("K4g", "read", "the statements K4 cites sit at the cited lines: proof_stream.rs 935 (commit; 945 its empty absorb, "
                        "950 the install), 960 (FoldPreview::new; copy at 967, absorb at 969), 985 (grind; fingerprint "
                        "at 991), and replay.rs 378 (send_nonce) and 399 (commit, within the cited 393-399)",
         {"commit starts": 935, "commit's empty absorb": 945, "commit installs the sponge": 950, "FoldPreview::new starts": 960,
          "copy of the sponge": 967, "nonce word absorb": 969, "FoldPreview::grind starts": 985, "start fingerprint": 991,
          "live send_nonce": 378, "commit called": 399},
         cited_lines, (tree[stream], tree[replay]),
         [("one line inserted at the top of proof_stream.rs", lambda s: ("\n" + s[0], s[1])),
          ("one line inserted at the top of replay.rs", lambda s: (s[0], "\n" + s[1]))])

    pristine_log = (RUNS / "events_all_pristine_nv30.log").read_text()
    fam = families(tree[stream])

    def attempt_order(inputs):
        log, family = inputs
        name = {v: k for k, v in family.items()}
        out = []
        for role in ("prover", "verifier"):
            rows = events(log, role)
            per_level = []
            for i, r in enumerate(rows):
                if r["kind"] != "FoldResponseNonce":
                    continue
                window = rows[i:i + 5]
                per_level.append((r["level"], [(w["kind"], w["family"]) for w in window[:4]], window[4]["kind"], name.get(window[4]["family"])))
            out.append(per_level)
        return out
    head = [("FoldResponseNonce", 104), ("GrindingNonce", 115), ("GrindingCheck", 115), ("Challenge", fam["FOLD_CHALLENGE"])]
    expected_levels = [(lv, head, "ProofAtoms", "NEXT_WITNESS") for lv in range(6)] + [(6, head, "ProofLength", "TERMINAL")]
    fact("K4f", "run", "attempt order in the real transcript, both sides, every level: nonce, proof-of-work counter, its "
                       "check squeeze, the fold challenge message, and only then the next commitment (the terminal payload at T)",
         [expected_levels, expected_levels], attempt_order, (pristine_log, fam),
         [("a public absorb between the nonce and the challenge at level 2", lambda s: (renumber_after(s[0], "prover", 623,
                                                                                      "PublicValue\tfamily=9\tinvocation=0\tlevel=2\tstage=1\tround=0\tgroup=0\tdetail=0\tatoms=4\tbytes=16\tchallenge_bytes=0"), s[1])),
          ("the next commitment before the challenge at level 0 on the verifier side", lambda s: (swap_events(s[0], "verifier", 8, 9), s[1]))])


def move_block(text, block, after):
    if text.count(block) != 1 or text.count(after) != 1:
        raise ValueError("move anchors not unique")
    without = text.replace(block, "")
    position = without.index(after)
    line_start = without.rfind("\n", 0, position) + 1
    statement_end = without.index(";\n", position) + 2 if without.find(";\n", position) >= 0 else position
    del line_start
    return without[:statement_end] + block + without[statement_end:]


def renumber_after(log, role, index, fields):
    out, shift = [], 0
    for line in log.splitlines():
        if line.startswith(f"[{role}] ") and "\t" in line:
            head, rest = line.split("\t", 1)
            number = int(head[len(role) + 3:])
            if number == index and not shift:
                out.append(f"[{role}] {number}\t{rest}")
                out.append(f"[{role}] {number + 1}\t{fields}")
                shift = 1
                continue
            line = f"[{role}] {number + shift}\t{rest}"
        out.append(line)
    return "\n".join(out) + "\n"


def swap_events(log, role, a, b):
    lines = log.splitlines()
    ia = next(i for i, line in enumerate(lines) if line.startswith(f"[{role}] {a}\t"))
    ib = next(i for i, line in enumerate(lines) if line.startswith(f"[{role}] {b}\t"))
    rest_a, rest_b = lines[ia].split("\t", 1)[1], lines[ib].split("\t", 1)[1]
    lines[ia], lines[ib] = f"[{role}] {a}\t{rest_b}", f"[{role}] {b}\t{rest_a}"
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------------------------------------------
# Part 6. Domain strings
# ---------------------------------------------------------------------------------------------------------------

EDIT_TAGS = (b"akita-pcs/offset-digest/v9", b"akita-pcs/offset-xof/v9")
LITERAL = re.compile(r'(b?)"((?:[^"\\]|\\.)*)"')


def unescape(body):
    out, i = bytearray(), 0
    simple = {"n": 10, "r": 13, "t": 9, "0": 0, "\\": 92, '"': 34, "'": 39}
    while i < len(body):
        ch = body[i]
        if ch != "\\":
            out += ch.encode()
            i += 1
        elif body[i + 1] == "x":
            out.append(int(body[i + 2:i + 4], 16))
            i += 4
        elif body[i + 1] == "u":
            close = body.index("}", i)
            out += chr(int(body[i + 3:close], 16)).encode()
            i = close + 1
        elif body[i + 1] == "\n":
            i += 2
            while i < len(body) and body[i] in " \t\n":
                i += 1
        else:
            out.append(simple[body[i + 1]])
            i += 2
    return bytes(out)


def literals(sources):
    """Every string and byte-string literal of the production sources: {(is_bytes, value): [site, ...]}."""
    out = {}
    for name, text in sorted(sources.items()):
        kept = R.drop_tests(R.blank(text, keep_strings=True))
        for m in LITERAL.finditer(kept):
            try:
                value = unescape(m.group(2))
            except (KeyError, ValueError, IndexError):
                continue
            out.setdefault((m.group(1) == "b", value), []).append(f"{name}:{R.line_of(kept, m.start())}")
    return out


def tag_forms(name):
    return {name, name.ljust(32, b"\0")} if len(name) <= 32 else {name}


def prefix_comparable(a, b):
    return a.startswith(b) or b.startswith(a)


def part6(tree):
    print("\n## 6. Domain strings")
    sources = {rel[len("crates/"):]: text for rel, text in tree.items() if production(rel)}
    for rel in git(JOLT, "ls-tree", "-r", "--name-only", "HEAD", JOLT_SRC).split():
        if rel.endswith(".rs"):
            sources["jolt-transcript/" + rel[len(JOLT_SRC):]] = git(JOLT, "show", f"HEAD:{rel}")
    for path in sorted(SPONGEFISH.glob("src/**/*.rs")):
        if path.name != "tests.rs":
            sources["spongefish/" + str(path.relative_to(SPONGEFISH / "src"))] = path.read_text()

    def domain_names(s):
        found = literals(s)
        return {value for (is_bytes, value) in found if is_bytes and re.match(rb"(akita|a16z|irtf)", value)}
    import ast
    checks_log = (OFF / "soundness-final" / "final_checks.log").read_text()
    proof_names = {ast.literal_eval(m.group(1)) for m in re.finditer(r"(?m)^   code domain (b'(?:[^'\\]|\\.)*'):", checks_log)}
    if len(proof_names) != 17:
        raise SystemExit(f"final_checks.log lists {len(proof_names)} code domains, expected 17")
    fact("D1", "read", "the byte-string literals naming an akita, a16z or irtf domain in the production sources of "
                       "Akita, jolt-transcript and spongefish are the 17 names of soundness-final/final_checks.log part 1",
         proof_names, domain_names, sources,
         [("a v9 tag added to the code", lambda s: {**s, "akita-transcript/src/proof_stream.rs": s["akita-transcript/src/proof_stream.rs"] + '\nconst X: &[u8] = b"akita-pcs/offset-digest/v9";\n'}),
          ("a tag renamed", lambda s: {**s, "akita-transcript/src/proof_stream.rs": replace_once(s["akita-transcript/src/proof_stream.rs"], 'b"akita-pcs/commitment-digest/v8"', 'b"akita-pcs/commitment/v8"')})])

    def clashes(s, bytes_only):
        found = literals(s)
        out = set()
        for (is_bytes, value), _ in found.items():
            if not value or (bytes_only and not is_bytes):
                continue
            renamed = {value, value.replace(b"/v8", b"/v9")} if value.startswith(b"akita-pcs/") else {value}
            for candidate in renamed:
                for tag in EDIT_TAGS:
                    if any(prefix_comparable(a, b) for a in tag_forms(tag) for b in tag_forms(candidate)):
                        out.add((is_bytes, value))
        return out
    fact("D2", "read", "no nonempty byte-string literal of any production source (not only the 17 named domains), nor "
                       "the v9 renaming of an akita-pcs literal, is prefix-comparable with T_DIG or T_OFF, written or zero-padded",
         set(), lambda s: clashes(s, True), sources,
         [("a short byte-string prefix `akita-pcs/` in jolt-transcript", lambda s: {**s, "jolt-transcript/setup.rs": s["jolt-transcript/setup.rs"] + '\nconst P: &[u8] = b"akita-pcs/";\n'}),
          ("an existing tag renamed to offset-xof/v8, whose v9 renaming is T_OFF", lambda s: {**s, "akita-transcript/src/proof_stream.rs": replace_once(
              s["akita-transcript/src/proof_stream.rs"], 'b"akita-pcs/commitment-digest/v8"', 'b"akita-pcs/offset-xof/v8"')})])
    fact("D3", "read", "among all string literals (text, not bytes) the only ones prefix-comparable with the edit's tags "
                       "are the directory name \"akita\" of akita-setup's cache path, which is hashed nowhere",
         {(False, b"akita")}, lambda s: clashes(s, False), sources,
         [("a text literal `akita-pcs/offset-digest/v9`", lambda s: {**s, "akita-types/src/proof/setup.rs": s["akita-types/src/proof/setup.rs"] + '\nconst T: &str = "akita-pcs/offset-digest/v9";\n'})])

    def versions(text):
        blanked = R.blank(text, keep_strings=True)
        version = int(re.search(r"pub const PROTOCOL_VERSION: u32 = (\d+);", blanked).group(1))
        pcs = sorted(set(re.findall(r'b"(akita-pcs/[^"]*)"', R.drop_tests(blanked))))
        return version, all(f"/v{version}" in name for name in pcs), len(pcs)
    fact("D4", "read", "the code is protocol version 8 and every akita-pcs tag of proof_stream.rs carries /v8, so the "
                       "edit's v9 tags are new",
         (8, True, 5), versions, tree["crates/akita-transcript/src/proof_stream.rs"],
         [text_mut("the code already at version 9", "pub const PROTOCOL_VERSION: u32 = 8;", "pub const PROTOCOL_VERSION: u32 = 9;")])

    def protocol_tag(text):
        body = R.squash(fn_body(text, "protocol_tag"))
        width = int(re.search(r"pub const TAG_BYTES: usize = (\d+);", code(text)).group(1))
        return width, "[0u8; TAG_BYTES]" in body or "[0; TAG_BYTES]" in body, "name.len() <= TAG_BYTES" in body or "name.len() > TAG_BYTES" in body
    fact("D5", "read", "jolt's protocol_tag zero-pads a name of at most 32 bytes to 32 bytes",
         (32, True, True), protocol_tag, git(JOLT, "show", f"HEAD:{JOLT_SRC}codec.rs"),
         [text_mut("64-byte tags", "pub const TAG_BYTES: usize = 32;", "pub const TAG_BYTES: usize = 64;")])


# ---------------------------------------------------------------------------------------------------------------
# Part 7. The planner patch is neutral at factor 1
# ---------------------------------------------------------------------------------------------------------------

def part7(md):
    print("\n## 7. G5: the planner patch and its neutrality")
    patch = (OFF / "pricing" / "planner-probe.patch").read_text()
    fact("P1", "run", "pricing/planner-probe.patch is byte for byte the difference between the patched working tree "
                      "and HEAD 999b59f0 (`git diff HEAD`)",
         patch, lambda diff: diff, git(AKITA, "diff", "HEAD"),
         [text_mut("one changed line in the tree's diff", "unwrap_or(1.0)", "unwrap_or(1.1)")])

    def stats(text):
        lines = text.splitlines()
        return (len([l for l in lines if l.startswith("diff --git ")]), sum(1 for l in lines if l.startswith("+") and not l.startswith("+++")),
                sum(1 for l in lines if l.startswith("-") and not l.startswith("---")))
    fact("P2", "read", "the patch touches 7 files, +217 and -16 lines", (7, 217, 16), stats, patch,
         [("one more added line", lambda text: text + "+extra\n")])

    def added(text):
        return "\n".join(l[1:] for l in text.splitlines() if l.startswith("+") and not l.startswith("+++"))

    def switches(text):
        new = R.drop_tests(R.blank(added(text), keep_strings=True))
        w2 = new[new.index("pub mod w2"):]
        w2 = w2[:R.match_brace(w2, w2.index("{")) + 1]
        defaults = {name: R.squash(R.fn_named(w2, name).body) for name in ("flag", "mul", "from_level")}
        env_reads_outside = len(re.findall(r"env::var", new)) - len(re.findall(r"env::var", w2))
        factor_uses = [R.squash(m.group(0)) for m in re.finditer(r"let factor = w2::mul\([^;]+;\s*if factor == 1\.0 \{ cap \} else \{[^}]+\}", new)]
        return defaults, env_reads_outside, len(re.findall(r"w2::mul\(", new)), len(factor_uses)
    fact("P3", "read", "every environment read of the patch is in its w2 module, whose switches default to off (flag "
                       "false, factor 1.0, level 0), and both uses of a cap factor return the planner's cap unchanged at exactly 1.0",
         ({"flag": '{ std::env::var(name).map(|v| v == "1").unwrap_or(false) }',
           "mul": "{ std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(1.0) }",
           "from_level": '{ std::env::var("W2_FROM_LEVEL").ok().and_then(|v| v.parse().ok()).unwrap_or(0) }'}, 0, 2, 2),
         switches, patch,
         [text_mut("a factor that defaults to 1.1", "unwrap_or(1.0)", "unwrap_or(1.1)"),
          text_mut("a flag that defaults to on", ".unwrap_or(false)", ".unwrap_or(true)"),
          text_mut("a cap multiplied also at factor 1.0", "+            if factor == 1.0 { cap } else { (cap as f64 * factor).ceil() as u128 }\n+        })\n+    };",
                   "+            (cap as f64 * factor).ceil() as u128\n+        })\n+    };"),
          ("an environment read outside w2", lambda text: text + '+fn sneak() -> bool { std::env::var("X").is_ok() }\n')])

    rerun = OFF / "fixes-final" / "planner-rerun"
    files = {name: (rerun / name).read_text() for name in ("C1_plan.tsv", "factor1_plan.tsv", "published.tsv", "C1_plan.exit", "factor1_plan.exit", "published.exit")}
    files["archived C1"] = (OFF / "completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv").read_text()
    files["archived factor1"] = (OFF / "completeness-v2/planner/L4x1_L5x1_Tx1.tsv").read_text()
    files["archived published"] = (OFF / "pricing/published.tsv").read_text()

    def body(text):
        return [l for l in text.splitlines() if not l.startswith("planner_seconds")]

    def reruns(f):
        return ([f[name].strip() for name in ("C1_plan.exit", "factor1_plan.exit", "published.exit")],
                body(f["C1_plan.tsv"]) == body(f["archived C1"]), body(f["factor1_plan.tsv"]) == body(f["archived factor1"]),
                body(f["published.tsv"]) == body(f["archived published"]))
    fact("P4", "run", "the three planner reruns in the patched tree exited 0 and reproduce the archived outputs apart "
                      "from the timing line",
         (["exit 0", "exit 0", "exit 0"], True, True, True), reruns, files,
         [("a rerun failed", lambda f: {**f, "factor1_plan.exit": "exit 1\n"}),
          ("the archived C1 plan has another cap", lambda f: {**f, "archived C1": f["archived C1"].replace("cap=1603011704", "cap=1603011705")})])

    def neutral(f):
        a, b = schedule_lines(f["factor1_plan.tsv"]), schedule_lines(f["published.tsv"])
        return len(a), [x.split("\t")[0] for x, y in zip(a, b) if x != y], len(a) == len(b)
    fact("P5", "run", "neutrality at factor 1.0 on the fp32_dense 30-variable row: the patched planner plans exactly the "
                      "seven schedule rows of the published artifact",
         (7, [], True), neutral, files,
         [("the patched planner changes the L4 cap at factor 1", lambda f: {**f, "factor1_plan.tsv": f["factor1_plan.tsv"].replace("cap=776026197", "cap=776026198")})])

    def c1_difference(f):
        a, b = schedule_lines(f["C1_plan.tsv"]), schedule_lines(f["factor1_plan.tsv"])
        changed = [(x, y) for x, y in zip(a, b) if x != y]
        caps = [(x.split("\t")[0], re.search(r"cap=(\d+)", x).group(1), re.search(r"cap=(\d+)", y).group(1),
                 re.sub(r"cap=\d+", "cap=", x) == re.sub(r"cap=\d+", "cap=", y)) for x, y in changed]
        return len(a) == len(b), caps
    fact("P6", "run", "C1 differs from the published schedule in the L5 cap only, 1,457,283,367 to 1,603,011,704",
         (True, [("L5", "1603011704", "1457283367", True)]), c1_difference, files,
         [("C1 also changes the L4 rank", lambda f: {**f, "C1_plan.tsv": f["C1_plan.tsv"].replace("L4\td_a=128\tblocks=8", "L4\td_a=128\tblocks=9")})])

    def plan_dumps(logs):
        def rows(log):
            return [l for l in log.splitlines() if not l.startswith("exit=")]
        return rows(logs[0]) == rows(logs[1]), len(plan_runs(logs[0]))
    fact("P7", "run", "the patched tree (no switch set) and pristine code derive the same grinding plan, proof bound and "
                      "proof estimate for the published row: the two plan dumps are equal line for line",
         (True, 519), plan_dumps, ((RUNS / "plan_dump_pristine.log").read_text(), (OFF / "referee-fixes/k5_plan_dump.log").read_text()),
         [("the patched tree's plan has another grind width", lambda s: (s[0], s[1].replace("grind_bits=12\tnonce_bits=19", "grind_bits=13\tnonce_bits=20", 1)))])

    def published_scalars(inputs):
        f, log = inputs
        _, scalars = tsv_rows(f["published.tsv"])
        return (int(scalars["proof_bound_bytes"]) - int(plan_scalar(log, "published_expanded_schedule_proof_bound")),
                int(scalars["proof_estimate_bytes"]) - int(plan_scalar(log, "published_expanded_schedule_proof_estimate_bytes")))
    fact("P8", "run", "the patched tree's `published` output carries the proof bound and estimate that pristine code "
                      "computes for the same artifact row",
         (0, 0), published_scalars, (files, (RUNS / "plan_dump_pristine.log").read_text()),
         [("the patched tree prints another bound", lambda s: ({**s[0], "published.tsv": s[0]["published.tsv"].replace("proof_bound_bytes\t75163", "proof_bound_bytes\t75164")}, s[1]))])
    del md


# ---------------------------------------------------------------------------------------------------------------
# Part 8. L15: the digit map, and the L0 and L1 inputs of rho_0 and rho_1
# ---------------------------------------------------------------------------------------------------------------

def rust_to_python(expression):
    """Translate a Rust integer expression built from literals, `self.log_basis`, shifts, `- 1` and `as u16`."""
    out = re.sub(r"\b(\d+)u(8|16|32|64|128)\b", r"\1", expression).replace("self.log_basis", "log_basis").strip()
    while out.endswith(" as u16"):
        inner = out[:-len(" as u16")].strip()
        if not (inner.startswith("(") and R.match_brace(inner.replace("(", "{").replace(")", "}"), 0) == len(inner) - 1):
            raise ValueError(f"cannot translate {expression!r}")
        out = f"({inner} & 0xFFFF)"
    if re.search(r"[^0-9a-z_ ()<&\-xF]", out) or " as " in out:
        raise ValueError(f"cannot translate {expression!r}")
    return out


def part8(tree):
    print("\n## 8. L15: the balanced digit map, and the plan rows behind rho_0 and rho_1")
    rel = "crates/akita-algebra/src/ring/cyclotomic/decomposition.rs"

    def digit_ranges(text):
        blanked = code(text)
        impl = blanked.index("impl BalancedSignedDigit for i8")
        body = R.squash(next(f for f in fns_of(blanked) if f.name == "from_biased_field" and f.start > impl).body)
        if body != "{ (field & mask).wrapping_sub(half_b) as Self }":
            raise ValueError(f"unexpected digit map {body}")
        callers = [f for f in fns_of(blanked) if f.body_start is not None and re.search(r"\bO::from_biased_field\(", f.body)]
        out = []
        for f in callers:
            mask = rust_to_python(re.search(r"let mask = ([^;]+);", f.body).group(1))
            half = rust_to_python(re.search(r"let half_b = ([^;]+);", f.body).group(1))
            ranges = []
            for log_basis in (7, 3):
                m, h = eval(mask, {"log_basis": log_basis}), eval(half, {"log_basis": log_basis})
                digits = set()
                for field in range(1 << 16):
                    value = ((field & m) - h) & 0xFF
                    digits.add(value - 256 if value >= 128 else value)
                ranges.append((min(digits), max(digits), len(digits)))
            out.append((f.name, ranges))
        return out
    fact("L15a", "read", "the code's biased-digit map, with the mask and half-basis its two callers pass, yields digits "
                         "in [-64, 63] at base 2^7 and [-4, 3] at base 2^3 (the expressions are parsed from the source and evaluated on all 16-bit fields)",
         [("small_signed_lanes", [(-64, 63, 128), (-4, 3, 8)]), ("small_signed_residues", [(-64, 63, 128), (-4, 3, 8)])],
         digit_ranges, tree[rel],
         [text_mut("half_b one bit too large in one caller", "let half_b = (1u32 << (self.log_basis - 1)) as u16;", "let half_b = (1u32 << self.log_basis) as u16;"),
          text_mut("an unbalanced digit map", "(field & mask).wrapping_sub(half_b) as Self\n    }\n}\n\n/// Truncation", "(field & mask) as Self\n    }\n}\n\n/// Truncation")])

    c1 = (OFF / "completeness-v2" / "planner" / "L4x1_L5x1.1_Tx1.tsv").read_text()

    def row_facts(text):
        rows, _ = tsv_rows(text)
        out = {}
        for lv in ("L0", "L1"):
            r = rows[lv]
            base_log, _digits = map(int, re.fullmatch(r"base2\^(\d+)x(\d+)", r["inner"]).groups())
            pm1, pm2 = (int(x) for x in re.fullmatch(r"pm1:(\d+),pm2:(\d+)", r["chal"]).groups())
            lo, hi = (int(x) for x in re.fullmatch(r"\[(-?\d+),(-?\d+)\]", r["interval"]).groups())
            out[lv] = (int(r["blocks"]), (1 << base_log) // 2, pm1 + 4 * pm2, int(r["A_width"]) * int(r["d_a"]), hi + 1, -lo + 1,
                       r["src"], r["A_route"].split("(")[0])
        return out
    rows = fact("L15b", "read", "C1 plan rows L0 and L1: rows, cell magnitude, squared mask weight, coordinates, tail "
                                "thresholds, source and route",
                {"L0": (1024, 64, 71, 5_242_880, 112_348, 149_797, "CanonicalCoefficientTable", "Linf"),
                 "L1": (110, 4, 31, 524_288, 1_912, 2_185, "CanonicalCoefficientTable", "Linf")},
                row_facts, c1,
                [text_mut("L0 with 2,048 rows", "L0\td_a=2048\tblocks=1024", "L0\td_a=2048\tblocks=2048"),
                 text_mut("L1 from a packed source", "src=CanonicalCoefficientTable\tin=57546368", "src=TensorSubfieldProjection\tin=57546368")])

    def rho(text):
        getcontext().prec = 60
        cited = {"L0": Decimal("0.003279282600"), "L1": Decimal("0.000000001500")}
        out = []
        for lv, (n_rows, cell, weight2, coords, upper, lower, _, _) in row_facts(text).items():
            var = Decimal(n_rows * weight2 * cell ** 2)
            value = Decimal(coords) * ((-(Decimal(upper) ** 2) / (2 * var)).exp() + (-(Decimal(lower) ** 2) / (2 * var)).exp())
            out.append(value <= cited[lv])
        return out
    fact("L15c", "exact", "rho_0 <= 0.0032792826 and rho_1 <= 0.0000000015, recomputed by Hoeffding from those row facts",
         [True, True], rho, c1,
         [text_mut("L0 with 2,048 rows", "L0\td_a=2048\tblocks=1024", "L0\td_a=2048\tblocks=2048"),
          text_mut("a narrower L1 interval", "interval=[-2184,1911]\tchal=pm1:31,pm2:0\tA_rank=1\tA_width=256", "interval=[-1184,1011]\tchal=pm1:31,pm2:0\tA_rank=1\tA_width=256")])
    del rows


def self_test():
    """The harness must fail a false fact, an uncaught mutation, an unapplied mutation and a broken extractor."""
    saved = (list(FAILS), list(DIFFS), list(COUNT))
    import contextlib
    cases = [("a true fact with a caught mutation", 2, lambda x: x * 2, 1, [("other input", lambda x: x + 1)], False),
             ("a false fact", 3, lambda x: x * 2, 1, [("other input", lambda x: x + 1)], True),
             ("a mutation the extractor does not see", 2, lambda x: 2, 1, [("other input", lambda x: x + 1)], True),
             ("a mutation that leaves the input unchanged", 2, lambda x: x * 2, 1, [("same input", lambda x: x)], True),
             ("a mutation that cannot be applied", "b", lambda x: x, "b", [text_mut("missing anchor", "zz", "y")], True),
             ("no mutation at all", 2, lambda x: x * 2, 1, [], True),
             ("an extractor that raises", 2, lambda x: x["k"], 1, [("other input", lambda x: x + 1)], True)]
    results = []
    for name, proof, extract, source, mutations, must_fail in cases:
        del FAILS[:]
        with contextlib.redirect_stdout(io.StringIO()):
            fact("T", "read", name, proof, extract, source, mutations)
        results.append((name, bool(FAILS) == must_fail))
    FAILS[:], DIFFS[:], COUNT[:] = saved
    print("## Harness self-test")
    for name, as_expected in results:
        print(f"{'PASS' if as_expected else 'FAIL'} harness: {name} -> {'fails' if name != cases[0][0] else 'passes'} as it must")
    if not all(ok for _, ok in results):
        raise SystemExit("the harness is broken")
    print()


def main():
    self_test()
    tree = akita_tree()
    md = (OFF / "completeness-final.md").read_text()
    part0(tree)
    primitives, preview_real = part1(tree, md)
    part2(tree, md, primitives, preview_real)
    part3(tree, md)
    part4(tree)
    part5(tree, primitives)
    part6(tree)
    part7(md)
    part8(tree)
    print(f"\n{COUNT[0]} facts, {COUNT[1]} mutations")
    if DIFFS:
        print("facts whose extracted value differs from the proof's:")
        for line in DIFFS:
            print("   " + line)
    print("every fact holds and every mutation is caught" if not FAILS else f"{len(FAILS)} FAILED: {', '.join(FAILS)}")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
