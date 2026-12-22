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
    "AdaptiveWindows.joint": (
        "∀ {ι Y : Type} [DecidableEq ι] [Fintype Y] (s : Finset ι) (f : Finset "
        "ι → ℚ) (mass : Finset ι → Y → Finset ι → ℚ) (error : Finset ι → Y → ℚ), (∀ a ⊆ s, ∀ t "
        "⊆ a, ∑ y, mass a y t = f t) → (∀ a ⊆ s, a.Nonempty → ∀ (y : Y), ∃ i ∈ a, ∀ t ⊆ "
        "a.erase i, |mass a y (insert i t) - mass a y t| ≤ error a y) → 2 * |f s - f ∅| ≤ ∑ a "
        "∈ s.powerset.erase ∅, 2 ^ a.card * ∑ y, error a y"
    ),
    "AlignedEnergy.price": (
        "∀ {n m d l : ℕ} (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → "
        "ℚ), AlignedEnergy.majorizes w v x y → ∀ (c : ℚ) (t q : Fin l → ℚ), (∀ (k : Fin l), 0 "
        "≤ q k) → (mean w fun i => AlignedEnergy.bill (fun a => x a i) c t q) ≤ mean v fun j "
        "=> AlignedEnergy.bill (fun a => y a j) c t q"
    ),
    "DependentCell.average": (
        "∀ {Ω J : Type} [Fintype Ω] [Fintype J] (w error : Ω → ℝ) (coeff mass "
        ": J → ℝ) (bias : J → Ω → ℝ) (var eps : ℝ), (∀ (x : Ω), 0 ≤ w x) → (∀ (j : J), 0 ≤ "
        "coeff j) → (∀ (x : Ω), 0 ≤ error x ∧ error x ≤ ∑ j, coeff j * bias j x) → (∀ (j : J), "
        "∑ x, w x * bias j x ≤ mass j) → ∑ j, coeff j ^ 2 ≤ var → ∑ j, mass j ^ 2 ≤ eps ^ 2 → "
        "(∑ x, w x * error x) ^ 2 ≤ var * eps ^ 2"
    ),
    "HeightPrice.price": (
        "∀ {a b k c w x W z : ℚ}, 0 < w → w ≤ W → 200 ≤ x → x ≤ 1557 → (∀ (t : ℚ), 200 ≤ t → t "
        "≤ 1557 → 0 < HeightPrice.budget a b t) → (alpha * w < c → 1557 < k ∧ k - x ≤ z ∧ ∀ t "
        "∈ ({200, 1557} : Finset ℚ), 5000 * (5 * c - 3 * w) * HeightPrice.budget a b t ^ 6 ≤ 37 * w * (k - "
        "t) ^ 6) → max (c - alpha * W) 0 ≤ beta * W * (z / HeightPrice.budget a b x) ^ 6"
    ),
    "LowAssembly.price": (
        "∀ {m n : ℕ} (d : Reached m n) (low err : Fin m → ℚ) (c a b u h : ℚ), 2 * (alpha + "
        "beta) ≤ c → 0 ≤ a → 0 ≤ u → (∀ (j : Fin m), 0 ≤ low j) → (∀ (j : Fin m), 0 ≤ err j) → "
        "(∀ (j : Fin m), let p := d.history j; mean p.raw (pooled p) ≤ c * V p + a + err j + u "
        "* low j) → ∑ j, d.mass j * err j ≤ b → ∑ j, d.mass j * low j ≤ h → expected d ≤ gamma "
        "/ gap * 5 * (scale - (alpha + beta) * ((scale - a) / c) + (alpha + beta) * ((b + u * "
        "h) / c))"
    ),
    "MaskParity.kernel_projection": (
        "∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] ["
        "AddCommGroup C] [Finite A] (f : A →+ B) (p : A →+ C), p.ker = (MaskParity.twice "
        "A).range → (MaskParity.twice B).ker ≤ f.range → Nat.card ↥(AddSubgroup.map p f.ker) * "
        "Nat.card ↥(MaskParity.twice B).ker = Nat.card ↥p.range"
    ),
    "NarrowEnergy.joint": (
        "∀ {m n : ℕ} (d : Reached m n) (e : Fin m → ℚ) (k b : ℚ), (∀ (j : Fin m), 0 ≤ e j) → "
        "(∀ (j : Fin m), let h := d.history j; mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + "
        "e j) → ∑ j, d.mass j * multiplier (d.history j).xD ≤ k → ∑ j, d.mass j * e j ≤ b → "
        "expected d ≤ gamma / gap * (NarrowEnergy.base * k + 5 * (alpha + beta) / 8 * b)"
    ),
    "PooledColumns.integrate": (
        "∀ {m n : ℕ} (d : Reached m n) (r c k b : ℚ) (e : Fin m → ℚ), 0 ≤ r → r ≤ 1 → alpha + "
        "beta ≤ r * c → alpha * k ≤ (1 - r) * scale → (alpha + beta) * k ≤ scale → (∀ (j : Fin "
        "m), 0 ≤ e j) → (∀ (j : Fin m), let h := d.history j; mean h.raw (pooled h) ≤ scale + "
        "c * (V h - k + e j)) → ∑ j, d.mass j * e j ≤ b → expected d ≤ gamma / gap * 5 * "
        "(scale - (alpha + beta) * k + (alpha + beta) * b)"
    ),
    "PriceDual.columns": (
        "∀ {n : ℕ} (h : Prefix n) (b f : Fin 512 → ℚ) (z : ℚ), (∀ (j : Fin 512), ↑(h.W j) ≤ b "
        "j) → ∑ j, ↑(h.W j) * f j ≤ (beta + z) * V h + PriceDual.remainder b f z"
    ),
    "PriceDual.bound": (
        "∀ {n : ℕ} (h : Prefix n) (b f : Fin 512 → ℚ) (z : ℚ), 0 ≤ z → (∀ (j : Fin 512), ↑(h.W "
        "j) ≤ b j) → mean h.raw (proposal h) ≤ ∑ j, ↑(h.W j) * f j → response h ≤ gamma / gap "
        "* 5 * ((z * scale + (alpha + beta) * PriceDual.remainder b f z) / (alpha + beta + z))"
    ),
    "ImageReserve.response": (
        "∀ {m n : ℕ} (d : Reached m n) (a : Fin m → ℚ), (∀ (j : Fin m), ImageReserve.Covered "
        "(d.history j).xD (a j)) → (∀ (j : Fin m), 7726610880 ≤ V (d.history j)) → "
        "ImageReserve.rate * expected d ≤ gamma / gap * (scale - (alpha + beta) * 7726610880) "
        "* (ImageReserve.rate - ImageReserve.baseline + ∑ j, d.mass j * a j)"
    ),
    "QuarterTurns.project": (
        "∀ {n : ℕ} {u v w z : Fin n → ℚ} {e r : ℚ}, QuarterTurns.Gram u v w z e r → ∀ (a b c d "
        ": ℚ), ∑ i, (a * u i + b * v i + c * w i + d * z i) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ "
        "2) * e + 2 * (a * b + b * c + c * d - d * a) * r"
    ),
    "QuotientWindows.selected": (
        "∀ {t : ℕ} (w : Raw t) (energy first quotient : Fin t → ℚ) (actual : ℚ), "
        "LowCover.prior * mean w first ≤ LowCover.firstError → LowCover.prior * mean w "
        "quotient ≤ LowCover.quotientError → (∀ (i : Fin t), energy i ≤ 1024 * 14336 - 6292232 "
        "+ 6292232 * first i + 191856 * quotient i) → LowCover.second * actual ≤ mean w energy "
        "→ actual ≤ 8388220 ∧ actual / 1024 < 8192"
    ),
    "QuotientWindows.universal": (
        "∀ {m n : ℕ} (d : Reached m n) (e : Fin m → ℚ), (∀ (j : Fin m), 0 ≤ e j) → (∀ (j : Fin "
        "m), let p := d.history j; mean p.raw (pooled p) ≤ 8 * V p - 62000000000 + e j) → ∑ j, "
        "d.mass j * e j ≤ 5000000001 / 5000000000 * (144649617071 + 62000000000) + (scale + "
        "62000000000) * (217 / 10 ^ 12) → 10 ^ 9 * expected d ≤ 11814468762"
    ),
    "SharedError.price": (
        "∀ {n m d l : ℕ} (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → "
        "ℚ) (e : Fin d → ℚ), SharedError.comparison w v x y e → ∀ (c : ℚ) (t q : Fin l → ℚ), "
        "(∀ (k : Fin l), 0 ≤ q k) → (mean w fun i => AlignedEnergy.bill (fun a => x a i) c t "
        "q) ≤ (mean v fun j => AlignedEnergy.bill (fun a => y a j) c t q) + (∑ k, q k) * ∑ a, "
        "e a"
    ),
    "ShiftedTail.narrower": (
        "∀ {m n : ℕ} (d : Reached m n) (a : Fin m → ℚ), (∀ (j : Fin m), ImageReserve.Covered "
        "(d.history j).xD (a j)) → ∑ j, d.mass j * a j ≤ 3899826 / 10 ^ 9 → ∑ j, d.mass j * "
        "ShiftedTail.tail (d.history j) (30000 / 10 ^ 9) ≤ 1000421 / 10 ^ 6 * (1808 / 10 ^ 9) "
        "→ expected d ≤ 100174 / 10 ^ 9"
    ),
    "SignedCarryCost.signed_cost": (
        "∀ {n : ℕ} (w : Raw n) (z : Fin n → ℤ) (q c : ℚ), ((mean w fun i => "
        "↑(SignedCarryCost.middle (z i)) ^ 2) = mean w fun i => ↑(SignedCarryCost.middle (-z "
        "i)) ^ 2) → (mean w fun i => ↑(z i) ^ 2) ≤ q → (mean w fun i => "
        "SignedCarryCost.correction (z i)) ≤ c → (mean w fun i => ↑(SignedCarryCost.middle (z "
        "i)) ^ 2) ≤ (q + c) / 256"
    ),
    "SignedEvent.original": (
        "∀ {n : ℕ} (w : Raw n) (c : SignedEvent.Columns n), SignedEvent.Fits w c 130000 1030 "
        "43132 → (27 / 100 < mean w fun i => SignedEvent.hit (c.score i)) ∧ 525 < mean w fun i "
        "=> max (c.score i - 1480) 0"
    ),
    "SignedEvent.variable_energy": (
        "∀ {n : ℕ} (w : Raw n) (c : SignedEvent.Columns n), SignedEvent.Fits w c 440000 400 "
        "23914 → (25 / 1000 < mean w fun i => SignedEvent.hit (c.score i)) ∧ 33 < mean w fun i "
        "=> max (c.score i - 1480) 0"
    ),
    "WeightedTail.excess": (
        "∀ {n m : ℕ} (w : Raw n) (W U : Fin n → Fin m → ℚ) (T : Fin n → ℚ), (∀ (i : Fin n) (j "
        ": Fin m), 0 ≤ W i j) → (∀ (i : Fin n), ∑ j, W i j ≤ 850 * 10 ^ 9) → (∀ (i : Fin n), ∑ "
        "j, W i j * (WeightedTail.rate * WeightedTail.high (U i j) ^ 4) ≤ (∑ j, W i j) * T i) "
        "→ (448 * 10 ^ 12 ≤ mean w fun i => ∑ j, W i j * (U i j - 201000)) → 17 < mean w fun i "
        "=> max (T i - 1480) 0"
    ),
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
