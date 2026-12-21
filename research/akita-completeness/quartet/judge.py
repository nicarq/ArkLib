import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("ARKLIB_ROOT", HERE.parents[2])).resolve()
sys.path.insert(0, str(ROOT / "research/akita-completeness"))
from leanpool import catalog
from leanpool.driver import Judge

PIN = "299fcd4a47438b99a7d6848716511c43468ca9672cb3069da86f5aeec6cd772f"
TARGETS = {
    "exception_mass": "count exceptional = 4153344",
    "marked_cap": "count marked ≤ 186253312",
    "few_cap": "count few ≤ 1404928",
    "split_mass": "count PairedLanes.split = 944111616",
    "total_mass": "count (fun _ _ _ _ => true) = 224 ^ 4",
    "bound_4000000": "Goal 4000000",
}
FINAL = {
    "Referee.threshold": "∀ (n : ℕ), Goal n ↔ 2908398 ≤ n",
    "Counter.exact_allowance": (
        "allowance (count exceptional) (count marked) (count few) (count PairedLanes.split) "
        "= (8219454142397 : ℚ) / 2826111456000000"
    ),
    "Referee.response_ceiling": (
        "613231 < Pricing.quote Pricing.response Pricing.quartic ∧ "
        "Pricing.quote Pricing.response Pricing.quartic ≤ 613232"
    ),
    "Referee.direct_ceiling": (
        "3080827 < Pricing.quote Pricing.direct Pricing.quartic ∧ "
        "Pricing.quote Pricing.direct Pricing.quartic ≤ 3080828"
    ),
    "Referee.rounded_input": (
        "Pricing.quote Pricing.response (2908398 / 10^9) ≤ 613232 ∧ "
        "Pricing.quote Pricing.direct (2908398 / 10^9) ≤ 3080828"
    ),
    "Referee.case_average": (
        "(∑ a, ∑ b, ∑ c, ∑ d, Comparison.mass a b c d * "
        "caseRate (exceptional a b c d) (marked a b c d) (few a b c d) "
        "(PairedLanes.split a b c d)) / 224^4 ≤ (2908398 : ℚ) / 10^9"
    ),
    "Pricing.old_quotes": (
        "625403 < Pricing.quote Pricing.response (4 / 1000) ∧ "
        "Pricing.quote Pricing.response (4 / 1000) ≤ 625404 ∧ "
        "3092804 < Pricing.quote Pricing.direct (4 / 1000) ∧ "
        "Pricing.quote Pricing.direct (4 / 1000) ≤ 3092805"
    ),
    "Pricing.response_fees": "Pricing.response = (580798978459636021, 11151249603000)",
    "Pricing.direct_fees": "Pricing.direct = (3048916352939759021, 10972106340000)",
    "ClimbA.few_mass": "count few = 1226560",
    "ClimbB.marked_mass": "count marked = 151623424",
    "Counter.impossible_2908397": "¬ Goal 2908397",
    "ClimbA.bound_2908398": "Goal 2908398",
}
EXACT = {
    **FINAL,
    "exception_alt": "count exceptional = 4153344",
    "few_alt": "count few ≤ 1404928",
    "marked_alt": "count marked ≤ 186253312",
    "FewAlt.union_bound": "count few ≤ 1235968",
    "MarkAlt.marked_union": "count marked ≤ 171114496",
    "weight_sum": "(∑ x, weight x) = 224",
}

judge = Judge(
    HERE,
    "PairedLanes",
    PIN,
    TARGETS,
    FINAL,
    "Best bound (ppb):",
    2908398,
    EXACT,
    {"marked_mass": FINAL["ClimbB.marked_mass"], "few_mass": FINAL["ClimbA.few_mass"]},
)
digest = catalog.digest
read_sources = judge.read_sources
environment = judge.environment
build = judge.build

main = judge.main

if __name__ == "__main__":
    main()
