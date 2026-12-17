from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
theorems = set()
for path in root.glob("*.lean"):
    theorems.update("AkitaInputs." + name for name in re.findall(
        r"^(?:theorem|lemma) ([\w.]+)", path.read_text(), re.M))
if "AkitaInputs.fromColumnTables" not in theorems:
    raise ValueError("Missing joint theorem")
if len(sys.argv) == 1:
    print("import Integrated")
    for name in sorted(theorems):
        print("#print axioms " + name)
else:
    log = " ".join(Path(sys.argv[1]).read_text().split())
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        unknown = {v.strip() for v in values.split(",")} - allowed
        if unknown:
            raise ValueError((name, unknown))
        seen.add(name)
    if seen != theorems:
        raise ValueError(theorems ^ seen)
    print(f"Checked {len(theorems)} local theorems. All use only standard Lean axioms.")
