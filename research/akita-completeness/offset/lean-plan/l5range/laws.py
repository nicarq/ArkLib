#!/usr/bin/env python3
"""Print the exact base-64 digit laws of a uniform Z_q element (budget.field_stats(64, 6)) as
integer counts indexed by digit + 32, for L5Range.lean.  Usage: python3 -I laws.py"""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "budget"))
import budget as b  # noqa: E402

laws = b.field_stats(64, 6)[2]
print("range", b.field_range(64, 6), "q", b.Q)
for d, law in enumerate(laws):
    assert min(law) >= -32 and max(law) <= 31 and sum(law.values()) == b.Q
    print(f"F64_{d}", [law.get(v, 0) for v in range(-32, 32)])
