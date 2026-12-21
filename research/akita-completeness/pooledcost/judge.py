import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("ARKLIB_ROOT", HERE.parents[2])).resolve()
sys.path.insert(0, str(ROOT / "research/akita-completeness"))
from leanpool.driver import Judge

PIN = "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
TARGETS = {
    "RawCost.identity": "∀ {n : ℕ} (h : Prefix n) (i : Fin n), proposal h i = max (pooled h i - allowance h) 0",
    "Variance.quarter": "∀ {n : ℕ} (w : Raw n) (z : Fin n → ℚ) (a : ℚ), mean w z < a → 4 * (a - mean w z) * mean w (fun i => max (z i - a) 0) ≤ variance w z",
    "Direct.bound_250000000": "Goal 250000000",
    "Absolute.ceiling": "Ceiling 12374771870",
}
EXACT = {
    "Absolute.priced_floor": (
        "∀ {n : ℕ} (t : Tariff) (e : Energy n), "
        "(∀ x, 3890937 ≤ t.cell 0 x) → (∀ x, 4700020 ≤ t.cell 1 x) → "
        "(∀ x, 2346248 ≤ t.cell 2 x) → (∀ x, 2322353 ≤ t.cell 3 x) → "
        "7726610880 ≤ V (priced t e)"
    ),
    "SquareCharge.zero_cost": (
        "∀ {n : ℕ} (h : Prefix n), 0 < credit h → "
        "variance h.raw (pooled h) ≤ 4 * credit h * "
        "(allowance h + credit h - mean h.raw (pooled h)) → response h = 0"
    ),
}
FINAL = {
    **EXACT,
    "Mask.integrate": (
        "∀ {m n r : ℕ} (d : Reached m n) (w : Fin m → Raw r) "
        "(q : Fin m → Fin r → ℚ) (bad : Fin m → Bool), "
        "(∀ j, 7726610880 ≤ V (d.history j)) → "
        "(∑ j, (if bad j then d.mass j else 0)) ≤ 204 / 10 ^ 12 → "
        "(∀ j, bad j = false → mean (d.history j).raw (proposal (d.history j)) ≤ "
        "mean (w j) (q j)) → expected d ≤ 2525 / 10 ^ 12 + "
        "∑ j, d.mass j * Mask.maskBill (d.history j) (w j) (q j)"
    ),
    "PhysicalCap.scaled": (
        "∀ {n : ℕ} (h : Prefix n) (k s e : ℚ), 0 ≤ e → 0 ≤ s → "
        "0 ≤ scale - (alpha + beta) * k → "
        "alpha + beta ≤ 5 * (scale - (alpha + beta) * k) * s → "
        "h.xD ≤ 4 / 5 + s * (V h + e - k) → "
        "response h ≤ gamma / gap * 5 * (scale - (alpha + beta) * k + (alpha + beta) * e)"
    ),
    "Independent.bound_250000000": "Goal 250000000",
    "ClimbA.bound_225199389": "Goal 225199389",
    "ClimbB.bound_225199400": "Goal 225199400",
    "Isolated.impossible_225199388": "¬ Goal 225199388",
    "Referee.threshold": "∀ (k : ℕ), Goal k ↔ 225199389 ≤ k",
    "Referee.ceiling_threshold": "∀ (k : ℕ), Ceiling k ↔ 12374771870 ≤ k",
    "Transfer.trajectory": (
        "∀ {m n r : ℕ} (d : Reached m n) (w : Fin m → Raw r) (t : Fin m → Fin r → ℚ) "
        "(bad : Fin m → Bool) (q : Fin m → ℚ), "
        "(∀ j, 7726610880 ≤ V (d.history j)) → "
        "(∑ j, (if bad j then d.mass j else 0) ≤ 204 / 10 ^ 12) → "
        "(∀ j, 0 ≤ q j) → (∀ j, d.mass j ≤ 1003291 / 10 ^ 6 * q j) → "
        "(∀ j, bad j = false → mean (d.history j).raw (proposal (d.history j)) ≤ "
        "mean (w j) (fun i => Transfer.units (d.history j) * t j i)) → "
        "10 ^ 9 * expected d ≤ 2525 / 1000 + "
        "20799 * ∑ j, q j * Transfer.surplus (w j) (t j)"
    ),
    "SquareCharge.target": (
        "∀ {n : ℕ} (h : Prefix n) (t : ℚ), 0 < credit h → 0 ≤ t → "
        "mean h.raw (pooled h) ≤ allowance h + credit h + t → "
        "variance h.raw (pooled h) ≤ 4 * (credit h + t) * "
        "(allowance h + credit h + t - mean h.raw (pooled h)) → "
        "response h ≤ gamma / gap * multiplier h.xD * t"
    ),
}
for name, floor, rate, charge in (
    ("rate_480", 480000000000, 3171118, 145),
    ("rate_all", 7726610880, 22378, 10553),
):
    FINAL[f"Mask.{name}"] = (
        "∀ {n r : ℕ} (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) (large : Fin r → Bool), "
        f"{floor} ≤ V h → allowance h ≤ cutoff * scale → "
        f"Mask.tail w large ≤ {rate} / 10 ^ 9 → "
        f"(∀ i, large i = false → q i ≤ {charge} / 10 ^ 9 * V h) → "
        "(∀ i, large i = true → q i ≤ scale - allowance h) → Mask.maskBill h w q = 0"
    )

judge = Judge(
    HERE,
    "PooledCost",
    PIN,
    TARGETS,
    FINAL,
    "Best variance coefficient in billionths",
    optimum=225199389,
)

main = judge.main

if __name__ == "__main__":
    main()
