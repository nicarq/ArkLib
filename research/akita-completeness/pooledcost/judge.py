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
    "LogSegments.price": (
        "∀ (p q x r t k g : ℝ), 0 < p → 0 < r → 0 ≤ t → r ^ 4096 = p → p * r ≤ q → t * q ≤ p * "
        "(x - g - k * Real.log p) → t + g + (k + t / 4096) * Real.log p ≤ x"
    ),
    "LogSegments.interval": (
        "∀ (a b p v k x r u : ℝ), 0 < a → a < b → a ≤ p → p ≤ b → 0 ≤ k → x + r * (a - u) ≤ v "
        "+ k * Real.log a → x + r * (b - u) ≤ v + k * Real.log b → x + r * (p - u) ≤ v + k * "
        "Real.log p"
    ),
    "LogSegments.cutoff": (
        "∀ (p a h x b f m : ℝ), 0 < f → 0 < m → x ≤ b → b + f / m * (p - a) ≤ x + f * h → p ≤ "
        "a + m * h"
    ),
    "LogSegments.square": (
        "∀ (p a x b h r d c : ℝ), 0 < r → 0 < d → 0 ≤ h → c ≤ r → b + d / (4 * r) + r * (p - "
        "a) ≤ x + c * h → p ≤ a + h + max (x - b) 0 ^ 2 / d"
    ),
    "SwitchFees.linear": (
        "∀ (p a x b h d : ℝ), 0 < d → b + d * (p - a) ≤ x + h → p ≤ a + (max (x - b) 0 + h) / "
        "d"
    ),
    "SwitchFees.selected": (
        "∀ (p v g : ℝ), p ≤ 2306 / 10 ^ 9 + 1000421 / 995000 * v → v ≤ 360 / 10 ^ 6 + 3590 / "
        "10 ^ 6 * g → g ≤ 1 → p ≤ 3973826553 / 10 ^ 12"
    ),
    "SwitchFees.sufficient": (
        "∀ (p v z g : ℝ), p ≤ 2306 / 10 ^ 9 + 1000421 / 995000 * v → v ≤ 1 / 10 ^ 7 + (z + "
        "1200000 * g) / 3310 → g ≤ (319372 / 10 ^ 7) ^ 4 → z ≤ 11911891011 / 10 ^ 9 → p ≤ 4 / "
        "1000"
    ),
    "SwitchFees.moment": (
        "∀ (p v z g : ℝ), p ≤ 2306 / 10 ^ 9 + 1000421 / 995000 * v → v ≤ 1 / 10 ^ 7 + z / "
        "11310000 + 1200000 * g / 1850 → g ≤ (319372 / 10 ^ 7) ^ 4 → z ≤ 37335415598 / 10 ^ 6 "
        "→ p ≤ 4 / 1000"
    ),
    "SwitchFees.divide": (
        "∀ (x y b t d : ℝ), 0 < d → min d (max (x + y - b) 0) ≤ min d (max (x - t) 0) + min d "
        "(max (y - (b - t)) 0)"
    ),
    "DigitOverlap.total": ("∑ i, DigitOverlap.ways i = 256"),
    "DigitOverlap.weighted": (
        "∀ (k l : ℕ) (p : (Fin k → Fin 31) → (Fin l → Fin 31) → ℝ) (scale : ℝ), (∀ (x : Fin k "
        "→ Fin 31) (y : Fin l → Fin 31), p x y ≤ scale * ∏ i, ((DigitOverlap.ways (x i) : ℝ) / 16)) "
        "→ ∑ x, ∑ y, p x y ≤ scale * 16 ^ k * 31 ^ l"
    ),
    "DigitOverlap.second": (
        "∀ (h d r u n : ℕ), r ≤ h → h < u → 8 * (u - r - 1) + d + r < 8 * n → 8 * (u - h - 1) "
        "+ d + h < 8 * n"
    ),
    "DigitOverlap.margin": (
        "∀ (p m r d j : ℕ), r ≤ d → m ≤ p → 4955 * p + 69000 ≤ 31999 * r + 954 * (p - 8 * "
        "(2047 - (j - r))) → 4955 * m + 69000 ≤ 31999 * d + 954 * (m - 8 * (2047 - (j - d)))"
    ),
    "MixedLane.coset": (
        "∀ {D K A B G : Type} [Fintype D] [Fintype K] [Fintype A] [Fintype B] [AddCommGroup B] "
        "[AddCommGroup G] (f : G → ℝ) (T : A → G) (U : B →+ G) (r : D → G) (lift : D × K ≃ A), "
        "(∀ (i : D) (k : K), ∃ b, T (lift (i, k)) = r i + U b) → ∑ a, ∑ b, f (T a + U b) = "
        "↑(Fintype.card K) * ∑ i, ∑ b, f (r i + U b)"
    ),
    "MixedLane.subgroup": (
        "∀ {D K A B G : Type} [Fintype D] [Fintype K] [Fintype A] [Fintype B] [AddCommGroup B] "
        "[AddCommGroup G] (f : G → ℝ) (T : A → G) (U : B →+ G) (r : D → G) (lift : D × K ≃ A), "
        "(∀ (i : D) (k : K), T (lift (i, k)) - r i ∈ U.range) → ∑ a, ∑ b, f (T a + U b) = "
        "↑(Fintype.card K) * ∑ i, ∑ b, f (r i + U b)"
    ),
    "MixedLane.weight": (
        "∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ 19963 / 10000 → y ≤ 8065 / 10000 → z ≤ "
        "3087 / 10000 → (x + y + z) * x ≤ 8 * (777 / 1000) ∧ (x + y + z) * y ≤ 4 * (777 / "
        "1000) ∧ (x + y + z) * z ≤ 2 * (777 / 1000)"
    ),
    "ThirdLoss.remaining": (
        "∀ (p q h b : ℕ), h ≤ 9718 → p ≤ q + b → q ≤ h → b ≤ 255 → p + (h - q) ≤ 9973"
    ),
    "ThirdLoss.high": (
        "∀ (h t r : ℕ), t + h ≤ 9718 → 8192 ≤ 4 * r + t → h ≤ 5100 ∧ 4096 + 4 * h + 2500 ≤ 32 "
        "* 1024 ∨ 5100 < h ∧ 4096 + 4 * h + 2500 ≤ 32 * r"
    ),
    "ThirdLoss.alternative": (
        "∀ (p q m : ℕ), m ≤ 3 → p ≤ 1024 * m → q + 1024 * m ≤ 10482 → p ≤ 2048 ∧ q ≤ 10482 ∨ m "
        "= 3 ∧ q ≤ 7410"
    ),
    "ThirdLoss.widths": (
        "∀ (m s : ℕ), 2850 * m + s ≤ 10482 → m ≤ 3 ∧ (m = 3 → s < 2250)"
    ),
    "ThirdLoss.price": (
        "∀ (v p z : ℝ), v * (158746444329 / 160000000000) - 79548 / 100000 * (v * (19190611 / "
        "32000000) + z) ≤ 64 / 100 * (200 / 199) * (977330 / 1000000000) → z ≤ 347276971 / "
        "1000000000 * v + 97104203 / 1000000000 * (3982 / 1000000) ∨ z ≤ 348795053 / "
        "1000000000 * v + 91757077 / 1000000000 * (3982 / 1000000) → p ≤ 18364866 / "
        "1000000000000 + v → p ≤ 3937927 / 1000000000"
    ),
    "ThirdLoss.active": (
        "∀ (v p z : ℝ), v * (158746444329 / 160000000000) - 79548 / 100000 * (v * (19190611 / "
        "32000000) + z) ≤ 64 / 100 * (200 / 199) * (919375 / 1000000000) → z ≤ 347276971 / "
        "1000000000 * v + 97104203 / 1000000000 * (3982 / 1000000) ∨ z ≤ 348795053 / "
        "1000000000 * v + 91757077 / 1000000000 * (3982 / 1000000) → p ≤ 18364866 / "
        "1000000000000 + v → p ≤ 3781862 / 1000000000"
    ),
    "DirectCentered.displacement": (
        "∀ (L M H S k B : ℝ), 50 * k - 49 ≤ L + M + H + S + B → max (50 * k - 49 - B - S - "
        "19264 - 1000) 0 ≤ max (L + M - 19264) 0 + max (H - 1000) 0"
    ),
    "PointRetry.inverse": (
        "∀ (p q x r : ℝ), 0 < p → 0 < r → r ^ 4096 = p → p * r ≤ q → 3397 * q ≤ p * (x - 3397 "
        "* (117655 / 4194304) * Real.log p) → p ≤ Real.exp ((x - 3397) / (403152563 / "
        "4194304))"
    ),
    "PointRetry.chord": (
        "∀ (p d c z a b : ℝ), 0 < d → 0 < c → 0 ≤ z → p ≤ 1 → p ≤ Real.exp ((z - d) / c) → "
        "Real.exp (-d / c) ≤ a → 1 ≤ a + b * d → 0 ≤ b → p ≤ a + b * z"
    ),
    "PointRetry.square": (
        "∀ (p d c z a : ℝ), 0 < d → 0 < c → p ≤ 1 → p ≤ Real.exp ((z - d) / c) → Real.exp ((2 "
        "* c - d) / c) ≤ a → p ≤ a + (z / d) ^ 2"
    ),
    "PointRetry.allocate": (
        "∀ (d t z g : ℝ), 0 < d → 0 ≤ t → 0 ≤ g → t * (2 * d - t) * min 1 (((z + g) / d) ^ 2) "
        "≤ z ^ 2 + 2 * t * g"
    ),
    "ScoreBudget.conditional": (
        "∀ {ι : Type} (s : Finset ι) (m q v : ι → ℝ) (x p : ℝ), (∀ i ∈ s, 0 ≤ m i) → (∀ i ∈ s, "
        "0 ≤ q i) → (∀ i ∈ s, 0 ≤ v i) → (∀ i ∈ s, v i ≤ q i ^ 4096) → ∑ i ∈ s, m i ≤ 1 → 0 < "
        "p → ∑ i ∈ s, m i * v i = p → 3397 * ∑ i ∈ s, m i * (v i * q i) ≤ p * (x - 3397 * "
        "(117655 / 4194304) * Real.log p) → p ≤ Real.exp ((x - 3397) / (403152563 / 4194304))"
    ),
    "ScoreBudget.capped": (
        "∀ {x hi cost z a : ℝ}, 0 ≤ a → 0 < cost → 0 ≤ hi → x ≤ 1 → x ≤ a + (z + hi) / cost → "
        "x ≤ a + (min cost z + hi) / cost"
    ),
    "ScoreBudget.low": (
        "∀ (p v hi z : ℝ), p ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 2 ^ 39 + v) → v ≤ "
        "756456 / 10 ^ 12 + (z + 2760 * hi) / 2365320 → hi ≤ 750000 * (306831 / 10 ^ 7) ^ 4 → "
        "z ≤ 7573512832 / 10 ^ 6 → p ≤ 4 / 1000"
    ),
    "ScoreBudget.all": (
        "∀ (p v z : ℝ), p ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 2 ^ 39 + v) → v ≤ 756456 / "
        "10 ^ 12 + z / 2393209 → z ≤ 9519152644 / 10 ^ 6 → p ≤ 4 / 1000"
    ),
    "ScoreBudget.endpoints": (
        "∀ (p p' v v' hi : ℝ), p ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 2 ^ 39 + v) → p' ≤ "
        "205 / 10 ^ 12 + 1000421 / 995000 * (1 / 2 ^ 39 + v') → v ≤ 2800026242 / 10 ^ 12 + (1 "
        "- 2800026242 / 10 ^ 12) * hi / 565 → v' ≤ 3946988927 / 10 ^ 12 → hi ≤ 750000 * "
        "(306831 / 10 ^ 7) ^ 4 → p ≤ 3994927763 / 10 ^ 12 ∧ p' ≤ 3968493282 / 10 ^ 12"
    ),
    "FewLabels.live": ("∀ (n d k : ℕ), d ≤ 23 → 14 * k ≤ d → n + k = 43 → 42 ≤ n"),
    "FewLabels.lastSix": (
        "∀ (h t r : ℕ), t + h ≤ 8694 → 8192 ≤ 4 * r + t → h ≤ 2700 ∧ 4096 + 4 * h + 2500 ≤ 32 "
        "* 1024 ∨ 2700 < h ∧ 4096 + 4 * h + 2500 ≤ 32 * r"
    ),
    "FewLabels.addPartners": (
        "∀ (s u c e t v : ℝ), 0 ≤ u → s ≤ c * u + e → c ≤ 3 * t → e ≤ 10 * v → 2 * s ≤ 6 * (t "
        "* u) + 20 * v"
    ),
    "FewLabels.price": (
        "∀ (v p z : ℝ), v * (158746444329 / 160000000000) - 79548 / 100000 * (v * (19190611 / "
        "32000000) + z) ≤ 64 / 100 * (200 / 199) * (977330 / 1000000000) → z ≤ 336802374 / "
        "1000000000 * v + 109509149 / 1000000000 * (3982 / 1000000) → p ≤ 18364940 / "
        "1000000000000 + v → p ≤ 3964768 / 1000000000"
    ),
    "SparseTaps.weighted": (
        "∀ {ι : Type} (s : Finset ι) (w g : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i * g i) "
        "^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * g i ^ 2"
    ),
    "SparseTaps.parity": (
        "∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ≤ 2046 / 1000 → y ≤ 827 / 1000 → (x + y) * x ≤ 8 * "
        "(736 / 1000) ∧ (x + y) * y ≤ 4 * (736 / 1000)"
    ),
    "SparseTaps.lifted": (
        "∀ {ι : Type} (s : Finset ι) (w b : ι → ℝ) (m : ℕ) (u L : ℝ), 0 ≤ u → 0 ≤ L → (∀ i ∈ "
        "s, 0 ≤ w i) → (∀ i ∈ s, b i ≤ u) → L * ∑ i ∈ s, w i ≤ (736 / 1000) ^ m * ↑s.card → L "
        "* ∑ i ∈ s, w i * b i ≤ (736 / 1000) ^ m * ↑s.card * u"
    ),
    "ForcedProduct.absorb": (
        "∀ {ι : Type*} (s : Finset ι) (v : ι → ℝ) (x : ℝ) (k : ℕ), (∀ i ∈ s, 0 ≤ v i) → (∀ "
        "i ∈ s, v i ≤ 1) → 0 < x → ↑k ≤ x → (x + ∑ i ∈ s, (1 - v i)) ^ k * ∏ i ∈ s, v i ≤ x ^ "
        "k"
    ),
    "FourierTariff.aggregate": (
        "∀ (low mid : ℚ), low ≤ (14336 * 1024 - 7549488 + 1000421 / 10 ^ 6 * ((1 / 2 ^ 41 + 2 "
        "* 41664 / 2 ^ 35) * 7549488 + (1441 * 1442 / 2 ^ 30 + 1 / 2 ^ 25) * 191856)) * "
        "(5000000001 / 5000000000) → mid ≤ 1024 * 9833414917 / (2 * 10 ^ 6) → low ≤ 7130966 ∧ "
        "mid ≤ 5034709 ∧ low + mid ≤ 12165675"
    ),
    "JointEnergyTail.square": (
        "∀ {x y w t q : ℚ}, 0 ≤ w → w ≤ 1 → 0 ≤ q → x ≤ t + q * y ^ 2 → w * x ≤ w * t + q * y "
        "^ 2"
    ),
    "JointEnergyTail.event": (
        "∀ {I : Type*} [Fintype I] (m w l z : I → ℚ) (u a b c d p : ℚ), (∀ (i : I), 0 ≤ m "
        "i) → (∀ (i : I), 0 ≤ w i) → (∀ (i : I), 0 < w i → u ≤ l i + z i) → ∑ i, m i * w i * l "
        "i ≤ a * ∑ i, m i * w i + b → ∑ i, m i * w i * z i ≤ c * ∑ i, m i * w i + d → 0 < u - "
        "a - c → b + d ≤ (u - a - c) * p → ∑ i, m i * w i ≤ p"
    ),
    "JointHingeBudget.supporting": (
        "∀ {n : ℕ} (t a p : Fin n → ℚ), (∀ (i : Fin n), 0 ≤ p i) → (∀ (i : Fin n), p i ≤ 1) → "
        "∑ i, p i * t i ≤ ∑ i, p i * a i + ∑ i, max (t i - a i) 0"
    ),
    "JointHingeBudget.contact": (
        "∀ {n : ℕ} (t a p : Fin n → ℚ), (∀ (i : Fin n), p i = 0 ∧ t i ≤ a i ∨ p i = 1 ∧ a i ≤ "
        "t i) → ∑ i, p i * t i = ∑ i, p i * a i + ∑ i, max (t i - a i) 0"
    ),
    "JointHingeBudget.debit": (
        "∀ {m n : ℕ} (x y d : Fin n → ℚ) (q g : Fin m → ℚ) (w : Fin m → Fin n → ℚ), (∀ (i : "
        "Fin n), x i ≤ y i) → (∀ (j : Fin m), 0 ≤ q j) → (∀ (i : Fin n), ∑ j, q j * w j i ≤ d "
        "i) → (∀ (j : Fin m), g j ≤ ∑ i, w j i * (y i - x i)) → ∑ i, d i * x i + ∑ j, q j * g "
        "j ≤ ∑ i, d i * y i"
    ),
    "LagWindow.window": (
        "∀ {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (E B : ℝ), ∑ i ∈ s, (x i + y i) ^ 2 ≤ E "
        "+ B → ∑ i ∈ s, (x i - y i) ^ 2 ≤ E - B → 2 * ∑ i ∈ s, x i ^ 2 ≤ E + √(E ^ 2 - B ^ 2)"
    ),
    "OrdinaryAtom.compare": (
        "∀ {n : ℕ} (w : Raw n) (z f g : Fin n → ℚ) (τ q : ℚ), 0 ≤ τ → (∀ (i : Fin n), 0 ≤ z i) "
        "→ (∀ (i : Fin n), z i ≤ 1) → mean w z ≤ q → (mean w fun i => (1 - z i) * f i + z i * "
        "g i) ≤ (mean w fun i => max (f i) (g i - τ)) + τ * q"
    ),
    "PacketAverage.simultaneous": (
        "∀ {ι : Type*} {κ : Type*} (s : Finset ι) (u : Finset κ) (w : ι → ℝ) (k : κ → ℝ) "
        "(x : κ → ι → ℝ) (b : ℝ), (∀ i ∈ s, 0 < w i) → ∑ i ∈ s, w i = 1 → (∀ a ∈ u, 0 ≤ k a) → "
        "(∀ a ∈ u, ∀ i ∈ s, 0 ≤ x a i) → (∀ i ∈ s, ∑ a ∈ u, k a * x a i ^ (w i)⁻¹ ≤ b) → ∑ a ∈ "
        "u, k a * ∏ i ∈ s, x a i ≤ b"
    ),
    "PacketPlane.average": (
        "∀ {ι : Type*} {κ : Type*} (s : Finset ι) (u : Finset κ) (w : ι → ℝ) (k : κ → ℝ) "
        "(x : κ → ι → ℝ) (b : ι → ℝ), (∀ i ∈ s, 0 < w i) → ∑ i ∈ s, w i = 1 → (∀ a ∈ u, 0 ≤ k "
        "a) → (∀ a ∈ u, ∀ i ∈ s, 0 ≤ x a i) → (∀ i ∈ s, w i * ∑ a ∈ u, k a * x a i ^ (w i)⁻¹ ≤ "
        "b i) → ∑ a ∈ u, k a * ∏ i ∈ s, x a i ≤ ∑ i ∈ s, b i"
    ),
    "PacketPlane.plane": (
        "∀ {ι : Type*} (s : Finset ι) (v n j : ι → ℝ) (a b c : ℝ), (∀ i ∈ s, v i ≤ a * n i "
        "+ b * j i + c) → ∑ i ∈ s, v i ≤ a * ∑ i ∈ s, n i + b * ∑ i ∈ s, j i + ↑s.card * c"
    ),
    "PacketTariff.response": (
        "∀ {m n : ℕ} (d : Reached m n), OppositePrice.priced d (49 / 16) 127291644525 → 10 ^ 9 "
        "* expected d ≤ 10645216482"
    ),
    "PacketTariff.joint": (
        "∀ {I : Type*} [Fintype I] (m w l z : I → ℚ), (∀ (i : I), 0 ≤ m i) → (∀ (i : I), 0 "
        "≤ w i) → (∀ (i : I), 0 < w i → 21985299 ≤ l i + z i) → ∑ i, m i * w i * l i ≤ "
        "10968033 * ∑ i, m i * w i + 57526188 / 1000 → ∑ i, m i * w i * z i ≤ 9175040 * ∑ i, m "
        "i * w i + 126696372 / 1000 → ∑ i, m i * w i ≤ 1 / 10"
    ),
    "PacketTariff.low": (
        "∀ {I : Type*} [Fintype I] (m w l : I → ℚ), (∀ (i : I), 0 ≤ m i) → (∀ (i : I), 0 ≤ "
        "w i) → (∀ (i : I), 0 < w i → 13396228 ≤ l i) → ∑ i, m i * w i * l i ≤ 13242065 * ∑ i, "
        "m i * w i + 1541626 / 10 ^ 7 → ∑ i, m i * w i ≤ 1 / 10 ^ 6"
    ),
    "QuarterSquare.cosine": (
        "∀ (x y : ℤ), 2 * QuarterSign.phase x * QuarterSign.phase y = QuarterSign.phase (x + "
        "y) + QuarterSign.phase (x - y)"
    ),
    "QuarterSquare.error": (
        "∀ (f e z : ℚ), -e ≤ f → 0 ≤ e → |z| ≤ 1 → z * f ≤ f + 2 * e"
    ),
    "QuarterSquare.second": (
        "∀ {m n : ℕ} (w : Raw m) (x : Fin m → Fin n → ℤ) (b : Fin n → Fin n → ℚ), (∀ (i j : "
        "Fin n), (mean w fun k => QuarterSign.phase (x k i + x k j) + QuarterSign.phase (x k i "
        "- x k j)) ≤ b i j) → (2 * mean w fun k => (∑ i, QuarterSign.phase (x k i)) ^ 2) ≤ ∑ "
        "i, ∑ j, b i j"
    ),
    "RareSignLoss.half_product": (
        "∀ {ι : Type*} (s : Finset ι) (x : ι → ℝ), (∀ (i : ι), |x i| ≤ 1 / 2) → s.Nonempty "
        "→ |∏ i ∈ s, x i| ≤ 1 / 2"
    ),
    "RareSignLoss.product": (
        "∀ {ι : Type*} {τ : Type*} (s : Finset ι) (t : Finset τ) (w : τ → ℝ) (x : ι → τ "
        "→ ℝ) (b : ℝ), 0 ≤ b → (∀ (j : τ), 0 ≤ w j) → (∀ (i : ι) (j : τ), |x i j| ≤ 1 / 2) → "
        "(∀ (i : ι), ∑ j ∈ t, w j * max (-x i j) 0 ≤ b) → ∑ j ∈ t, w j * max (-∏ i ∈ s, x i j) "
        "0 ≤ b"
    ),
    "SignedBlockProduct.lower": (
        "∀ {ι : Type*} (s : Finset ι) (x y e : ι → ℝ) (α : ℝ), 0 ≤ α → (∀ (i : ι), 0 ≤ x i) "
        "→ (∀ (i : ι), x i ≤ 1) → (∀ (i : ι), |y i| ≤ 1) → (∀ (i : ι), 0 ≤ e i) → (∀ (i : ι), "
        "(1 + α) * x i - α - e i ≤ y i) → (1 + α) * ∏ i ∈ s, x i - α - ∑ i ∈ s, e i ≤ ∏ i ∈ s, "
        "y i"
    ),
    "SignedBlockProduct.pair_upper": (
        "∀ (x u y z α e f : ℝ), 0 ≤ x → x ≤ 1 → u ≤ 1 → 0 ≤ z → z ≤ 1 → 0 ≤ α → α ≤ 1 → 0 ≤ e "
        "→ 0 ≤ f → y ≤ (1 - α) * x + α + e → z ≤ (1 - α) * u + α + f → y * z ≤ (1 - α) * (x * "
        "u) + α + (e + f)"
    ),
    "SignedBlockProduct.upper": (
        "∀ {ι : Type*} (s : Finset ι) (x y e : ι → ℝ) (α : ℝ), 0 ≤ α → α ≤ 1 → (∀ (i : ι), "
        "0 ≤ x i) → (∀ (i : ι), x i ≤ 1) → (∀ (i : ι), |y i| ≤ 1) → (∀ (i : ι), 0 ≤ e i) → (∀ "
        "(i : ι), |y i| ≤ (1 - α) * x i + α + e i) → |∏ i ∈ s, y i| ≤ (1 - α) * ∏ i ∈ s, x i + "
        "α + ∑ i ∈ s, e i"
    ),
    "SpectralDebit.simplex": (
        "∀ (u v h c a b x y z t : ℚ), 0 < h → u ≤ h → 0 ≤ v → v ≤ u → x ≤ c → y ≤ c + a * h → "
        "z ≤ c + a * h + b * h → h * t ≤ (h - u) * x + (u - v) * y + v * z → t ≤ c + a * u + b "
        "* v"
    ),
    "SpectralDebit.charge": (
        "∀ {n : ℕ} (w : Raw n) (u v f : Fin n → ℚ) (a b c k d : ℚ), 0 ≤ a → 0 ≤ b → mean w u ≤ "
        "k → mean w v ≤ k - d → (∀ (i : Fin n), f i ≤ c + a * u i + b * v i) → mean w f ≤ c + "
        "(a + b) * k - b * d"
    ),
    "SpectralDebit.windows": (
        "∀ {n : ℕ} (w : Raw n) (x y : Fin n → ℚ) (u v : ℚ), (mean w fun i => x i ^ 2) ≤ u → "
        "(mean w fun i => y i ^ 2) ≤ v → (2 * mean w fun i => x i * y i) ≤ u + v"
    ),
    "BitFiber.ambiguity": (
        "∀ {F E V : Type} [Field F] [Field E] [_root_.Module F E] [IsScalarTower F E E] "
        "[FiniteDimensional F E] [AddCommGroup V] [_root_.Module F V] (C D : Submodule F E) (W "
        ": Submodule F (V × E)) (L : E → Submodule F E) (previous : E → V), (∀ (z : E), L z ≤ "
        "C) → (∀ (z a : E), a ∈ L z → (previous a, a * z) ∈ W) → (∀ (v : E), (0, v) ∈ W → v ∈ "
        "D) → ∀ (x y : E), x ≠ y → Module.finrank F ↥(L x) + Module.finrank F ↥(L y) ≤ "
        "Module.finrank F ↥C + Module.finrank F ↥D"
    ),
    "BitFiber.trace": (
        "∀ (n l : ℕ) (k e m : ℕ → ℕ), k 0 ≤ e 0 → (∀ i ≤ n, l ≤ k i) → (∀ i < n, k (i + 1) ≤ k "
        "i) → (∀ i < n, m i = 0 ∨ m i = 1 ∧ 2 * k (i + 1) ≤ k i + e (i + 1)) → l * ∑ i ∈ "
        "Finset.range n, m i + k n ≤ ∑ i ∈ Finset.range (n + 1), e i"
    ),
    "BitFiber.sparse": (
        "∀ (l t j r : ℕ), t < 4 * l → l ≤ r → l * j + r ≤ t → 1 + j ≤ 3"
    ),
    "BitFiber.encode": (
        "∀ {S I A : Type} [Fintype S] [Fintype I] [Fintype A] [Nonempty A] (m : S → Finset I) "
        "(a : S → I → A) (b : ℕ), (∀ (s : S), (m s).card ≤ b) → (∀ (s t : S), m s = m t → (∀ i "
        "∈ m s, a s i = a t i) → s = t) → Fintype.card S ≤ 2 ^ Fintype.card I * Fintype.card A "
        "^ b"
    ),
    "BitFiber.correction": (
        "∀ {F : Type} [Field F] {X Y : Type} [AddCommGroup X] [_root_.Module F X] "
        "[FiniteDimensional F X] [AddCommGroup Y] [_root_.Module F Y] (f : X →ₗ[F] Y) (W S : "
        "Submodule F X), S ≤ f.ker → Module.finrank F ↥S + Module.finrank F ↥W + "
        "Module.finrank F ↥f.range ≤ Module.finrank F ↥(S ⊓ W) + Module.finrank F X + "
        "Module.finrank F ↥(Submodule.map f W)"
    ),
    "BitFiber.band": (
        "∀ (R r : ℕ), R ≤ 8 * r → 2 ≤ r → 32 * 256 + 3072 * R + 8192 ≤ 32768 * r"
    ),
    "BitFiber.recovery": (
        "∀ (h y l t r : ℕ), t + h ≤ 7670 + y → 4 * l ≤ t → y + 2048 ≤ r + l → 2048 + 8 * h + "
        "2128 ≤ 32 * r ∧ 4096 + 4 * h + 80 ≤ 32 * r"
    ),
    "CubicPhase.shift": (
        "∀ {K : Type} [Field K] (a b c d e f g h x y z : K), a ≠ 0 → CubicPhase.phase a b c d "
        "e f g h (x - d / a) (y - c / a) (z - b / a) = a * x * y * z + (e - b * c / a) * x + "
        "(f - b * d / a) * y + (g - c * d / a) * z + CubicPhase.phase a b c d e f g h (-(d / "
        "a)) (-(c / a)) (-(b / a))"
    ),
    "CubicPhase.pair": (
        "∀ {K : Type} [Field K] (a b c d e f : K), a ≠ 0 → CubicPhase.independent e f b c d a "
        "→ e - b * c / a ≠ 0 ∨ f - b * d / a ≠ 0"
    ),
    "CubicPhase.two": (
        "∀ {K : Type} [Field K] (a b c d e f g : K), a ≠ 0 → CubicPhase.independent e f b c d "
        "a → CubicPhase.independent e g c b d a → CubicPhase.independent f g d b c a → e - b * "
        "c / a ≠ 0 ∧ f - b * d / a ≠ 0 ∨ e - b * c / a ≠ 0 ∧ g - c * d / a ≠ 0 ∨ f - b * d / a "
        "≠ 0 ∧ g - c * d / a ≠ 0"
    ),
    "CubicPhase.eliminate": (
        "∀ {K : Type} [Field K] (a e y z : K), a ≠ 0 → e ≠ 0 → a * y * z + e = 0 → y ≠ 0 ∧ z = "
        "-e / (a * y)"
    ),
    "JointAddress.remove": (
        "∀ {F V W : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [AddCommGroup W] "
        "[_root_.Module F W] (H A Z : Submodule F V) (p : V →ₗ[F] W), A ≤ Z → A ≤ p.ker → "
        "Submodule.map p ((H ⊔ A) ⊓ Z) = Submodule.map p (H ⊓ Z)"
    ),
    "JointAddress.projected": (
        "∀ {F V W : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup W] [_root_.Module F W] (H T A Z : Submodule F V) (p : V →ₗ[F] W) (d "
        ": ℕ), Module.finrank F ↥(T ⊓ Z) ≤ 2048 → T ≤ H → Module.finrank F ↥H ≤ Module.finrank "
        "F ↥T + (6646 + d) → A ≤ Z → A ≤ p.ker → Module.finrank F ↥(Submodule.map p ((H ⊔ A) ⊓ "
        "Z)) ≤ 2048 + 6646 + d"
    ),
    "JointAddress.line": (
        "∀ {F V W : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup W] [_root_.Module F W] (p : V →ₗ[F] W), Module.finrank F V = 1 → p ≠ "
        "0 → Function.Injective ⇑p"
    ),
    "JointAddress.cap": (
        "∀ (a b c d e v : ℚ), 0 ≤ v → a ≤ 72939685 / 1000000000 * v → b ≤ 83961038 / "
        "1000000000 * v → c ≤ (2383013 / 1000000000 + 44410246 / 1000000000 + 14344176 / "
        "1000000000) * v → d ≤ (5062881 / 1000000000 + 44410246 / 1000000000 + 14344176 / "
        "1000000000) * v → e ≤ (172329 / 1000000 + 1 / 1000000000) * v → a + b + c + d + e ≤ "
        "454184779 / 1000000000 * v"
    ),
    "JointScore.split": (
        "∀ (x y z a b h k u : ℚ), 0 < h → 0 < k → 0 ≤ z → 0 ≤ u → u ≤ 1 → b ≤ a + x + y + z → "
        "u * b ≤ u * (a + 3 * h / 4 + k / 2) + x ^ 4 / (4 * h ^ 3) + y ^ 2 / (2 * k) + z"
    ),
    "JointScore.integrate": (
        "∀ (v p q r b a z t m f e : ℚ), v * q - r * (v * b + z) ≤ t * m → z ≤ a * v + f → 0 ≤ "
        "r → p ≤ e + v → 0 < q - r * (b + a) → p ≤ e + (t * m + r * f) / (q - r * (b + a))"
    ),
    "JointScore.large": (
        "∀ (v p z : ℚ), v * (317832282129 / 200960000000) - 100521 / 78500 * (v * (19190611 / "
        "32000000) + z) ≤ 200 / 199 * (919375 / 1000000000) → z ≤ 402026625 / 1000000000 * v + "
        "39704832 / 1000000000 * (3982 / 1000000) → p ≤ 17923467 / 1000000000000 + v → p ≤ "
        "3787487 / 1000000000"
    ),
    "JointScore.middle": (
        "∀ (v p z : ℚ), v * (53092956091 / 50240000000) - 25041 / 31400 * (v * (19190611 / "
        "32000000) + z) ≤ 200 / 199 * (919375 / 1000000000) → (4 / 1000 < v → z ≤ 485502564 / "
        "1000000000 * v + 39234160 / 1000000000 * (3982 / 1000000)) → p ≤ 17923467 / "
        "1000000000000 + v → p ≤ 5497876 / 1000000000"
    ),
    "JointScore.general": (
        "∀ (v p z : ℚ), v * (318833789921 / 435200000000) - 360739 / 680000 * (v * (19190611 / "
        "32000000) + z) ≤ 200 / 199 * (919375 / 1000000000) → (4 / 1000 < v → z ≤ 643616513 / "
        "1000000000 * v + 39234160 / 1000000000 * (3982 / 1000000)) → p ≤ 17923467 / "
        "1000000000000 + v → p ≤ 13804438 / 1000000000"
    ),
    "MaskRestriction.fiber": (
        "∀ {F V J : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup J] [_root_.Module F J] (f : V →ₗ[F] J) (S : Submodule F V), "
        "Module.finrank F ↥(Submodule.map f S) + Module.finrank F ↥(S ⊓ f.ker) = "
        "Module.finrank F ↥S"
    ),
    "MaskRestriction.supported": (
        "∀ {F V J L : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional "
        "F V] [AddCommGroup J] [_root_.Module F J] [AddCommGroup L] [_root_.Module F L] (f : V "
        "→ₗ[F] J) (g : V →ₗ[F] L), Module.finrank F ↥f.range + Module.finrank F "
        "↥(Submodule.map g f.ker) = Module.finrank F ↥(Submodule.map f g.ker) + Module.finrank "
        "F ↥g.range"
    ),
    "MaskRestriction.width": (
        "∀ {F V J L : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional "
        "F V] [AddCommGroup J] [_root_.Module F J] [AddCommGroup L] [_root_.Module F L] (f : V "
        "→ₗ[F] J) (g : V →ₗ[F] L) (N p u : ℕ), Module.finrank F ↥f.range + p = N → "
        "Module.finrank F ↥g.range ≤ 4094 → u ≤ Module.finrank F ↥(Submodule.map g f.ker) → N "
        "+ u ≤ Module.finrank F ↥(Submodule.map f g.ker) + p + 4094"
    ),
    "MaskRestriction.restrict": (
        "∀ {F V L : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup L] [_root_.Module F L] (f : V →ₗ[F] L) (S : Submodule F V) (d : ℕ), "
        "Module.finrank F V ≤ Module.finrank F ↥S + d → Module.finrank F ↥f.range ≤ "
        "Module.finrank F ↥(Submodule.map f S) + d"
    ),
    "MaskRestriction.different": (
        "∀ {F V L : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup L] [_root_.Module F L] (f : V →ₗ[F] L) (S : Submodule F V) (d k l r "
        ": ℕ), Module.finrank F V ≤ Module.finrank F ↥S + d → k * l ≤ Module.finrank F "
        "↥f.range → k * (r - 1) + d < k * l → k * (r - 1) < Module.finrank F ↥(Submodule.map f "
        "S)"
    ),
    "MaskRestriction.affine": (
        "∀ {F V L : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup L] [_root_.Module F L] (f : V →ₗ[F] L) (S : Submodule F V) (d k l r "
        ": ℕ), Module.finrank F V ≤ Module.finrank F ↥S + d → k * l ≤ Module.finrank F "
        "↥f.range → (k + 1) * (r - 1) + d < k * l → (k + 1) * (r - 1) < Module.finrank F "
        "↥(Submodule.map f S)"
    ),
    "MaskRestriction.conditional": (
        "∀ (s h d r u l : ℕ), r ≤ h → h < u → (s + 1) * (u - r - 1) + d + r < s * l → (s + 1) "
        "* (u - h - 1) + (d + h) < s * l"
    ),
    "MaskSample.list": (
        "∀ {F I Z : Type} [Field F] [Fintype I] [Fintype Z] (A : I → Finset F), (∀ (i : I), (A "
        "i).card ≤ 31) → ∀ (U : Submodule F (I → F)) (S : Finset Z) (digits : Z → I → F), (∀ z "
        "∈ S, ∀ (i : I), digits z i ∈ A i) → (∀ z ∈ S, digits z ∈ U) → ∀ {Y : Type} "
        "[DecidableEq Y] (read : Z → Y) (decode : (I → F) → Y), (∀ z ∈ S, decode (digits z) = "
        "read z) → ∀ (K d : ℕ), Module.finrank F ↥U ≤ d → (∀ (y : Y), (Finset.univ.filter (fun z => read z = y)).card ≤ "
        "K) → S.card ≤ 31 ^ d * K"
    ),
    "MaskSample.draws": (
        "∀ (b : ℕ) (x y : ℝ) (u : ℕ → ℝ), u 0 = 1 → (∀ j ≤ b, 0 ≤ u j) → (∀ j < b, u j * (x - "
        "y) ≤ u (j + 1)) → max (x - y) 0 ^ b ≤ u b"
    ),
    "MaskSample.remove": (
        "∀ {Z : Type} [Fintype Z] (w t : Z → ℝ) (bad : Finset Z) (C A : ℝ), 0 < C → (∀ (z : "
        "Z), 0 ≤ w z) → (∀ (z : Z), 0 ≤ t z) → (∀ z ∈ bad, C ≤ t z) → ∑ z, w z * t z ≤ A → ∑ z "
        "∈ bad, w z ≤ A / C"
    ),
    "MaskSample.opposite": (
        "∀ (p a b c d : ℝ), 0 ≤ p → p ≤ 1 → b ≤ a → c ≤ d → (1 - p) * a * c + p * b * d ≤ ((1 "
        "- p) * a + p * b) * ((1 - p) * c + p * d)"
    ),
    "OpenSlope.averaged": (
        "∀ {F T X V : Type} [Fintype F] [AddGroup F] [DecidableEq F] [Nontrivial F] [Fintype "
        "T] [Fintype X] [Fintype V] [Zero V] [DecidableEq V] (p : T → X → V → F) (hit : T → X "
        "→ Bool) (bad : T → V → Bool), (∀ (t : T) (x : X), hit t x = true → ∀ (v : V), p t x v "
        "= 0) → (∀ (t : T) (x : X), hit t x = false → OpenSlope.Spread (p t x)) → (∀ (t : T) "
        "(v : V), bad t v = false → OpenSlope.Spread fun x => p t x v) → ∀ (d : ℝ), 0 ≤ d → (∀ "
        "(v : V), v ≠ 0 → (∑ t, if bad t v = true then 1 else 0) ≤ d) → (↑(Fintype.card V) * ∑ "
        "t, ∑ x, if hit t x = true then 1 else 0) ≤ ↑(Fintype.card X) * (↑(Fintype.card T) + "
        "↑(Fintype.card V) * d)"
    ),
    "PointBands.lowProjection": (
        "∀ {F V W : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup W] [_root_.Module F W] [FiniteDimensional F W] (H T Z : Submodule F "
        "V) (p : V →ₗ[F] W), T ≤ H → Module.finrank F ↥H ≤ Module.finrank F ↥T + (6646 + 1024) "
        "→ Module.finrank F ↥(T ⊓ Z) ≤ 2048 → ∀ (U : Fin 9 → Submodule F W) (join : ((i : Fin "
        "9) → ↥(U i)) →ₗ[F] W), Function.Injective ⇑join → join.range ≤ Submodule.map p (H ⊓ "
        "Z) → Module.finrank F ↥(H ⊓ Z ⊓ p.ker) + ∑ i, Module.finrank F ↥(U i) ≤ 9718"
    ),
    "PointBands.hidden": (
        "∀ (a b : ℕ), a + b ≤ 9718 → (a ≤ 4800 ∨ b ≤ 7000) ∧ (a ≤ 7000 ∨ b ≤ 7000)"
    ),
    "PointBands.omitted": (
        "∀ (p : Fin 10 → ℕ), ∑ i, p i ≤ 9458 → (Finset.univ.filter (fun i => 2450 < p i)).card ≤ 3"
    ),
    "PointTransfer.adaptive": (
        "∀ {X I : Type} [Fintype X] [Fintype I] (w : X → ℝ) (f : X → I → ℝ) (b : I → ℝ) (t : X "
        "→ I → ℝ) (h B : ℝ), (∀ (x : X), 0 ≤ w x) → (∀ (x : X) (i : I), 0 ≤ f x i) → (∀ (x : "
        "X) (i : I), t x i ≤ b i) → (∀ (i : I), 0 ≤ b i) → (∀ (i : I), ∑ x, w x * f x i ≤ h) → "
        "∑ i, b i ≤ B → 0 ≤ h → ∑ x, w x * ∑ i, t x i * f x i ≤ h * B"
    ),
    "PointTransfer.common": (
        "∀ {X : Type} [Fintype X] (w z t u y : X → ℝ) (a b c v : ℝ), (∀ (x : X), 0 ≤ w x) → (∀ "
        "(x : X), 0 ≤ u x) → 0 ≤ c → ∑ x, w x ≤ 1 → 0 ≤ b → (∀ (x : X), z x ≤ t x * u x + b + "
        "c * y x) → (∀ (x : X), t x ≤ a) → ∑ x, w x * y x ≤ 1 → ∑ x, w x * u x = v → ∑ x, w x "
        "* z x ≤ a * v + b + c"
    ),
    "PointTransfer.finish": (
        "∀ (v a x y t : ℚ), 0 ≤ v → a ≤ (72939685 + 83961038 + 2) / 1000000000 * v → x ≤ "
        "(2383013 + 10304690) / 1000000000 * v → y ≤ 246507138 / 1000000000 * v → t ≤ 38089 / "
        "1000000 * v → a + x + y + t ≤ 454184779 / 1000000000 * v"
    ),
    "TaperPrice.upper": (
        "∀ (x y t z : ℝ), x ≤ y → x ≤ z → 0 ≤ t → t ≤ 1 → x ≤ (1 - t) * y + t * z"
    ),
    "TaperPrice.interpolate": (
        "∀ (f f₀ f₁ p p₀ p₁ s t E : ℝ), 0 ≤ t → t ≤ 1 → f ≤ (1 - t) * f₀ + t * f₁ → (1 - t) * "
        "p₀ + t * p₁ ≤ p + E → f₀ ≤ s + p₀ → f₁ ≤ s + p₁ → 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p + E ∧ f ≤ s "
        "+ (p + E)"
    ),
    "TaperPrice.integrate": (
        "∀ (u f s p q : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ p → 0 ≤ q → f ≤ (s + p + (s + q)) / 2 → u * f "
        "≤ s * u + (p + q) / 2"
    ),
    "TaperPrice.partners": (
        "∀ (f y z r s : ℚ), y ≤ z → z ≤ r + 64 * f + 3 / 10 * (s - 4 * r) → (y - r) / 512 ≤ f "
        "/ 8 + 3 / 2 * ((s - 4 * r) / (512 * 5))"
    ),
    "TaperPrice.all": (
        "∀ (v p z : ℚ), v * (317832282129 / 200960000000) - 100521 / 78500 * (v * (19190611 / "
        "32000000) + z) ≤ 200 / 199 * (919375 / 1000000000) → z ≤ 331508287 / 1000000000 * v + "
        "110375259 / 1000000000 * (3982 / 1000000) → p ≤ 18364940 / 1000000000000 + v → p ≤ "
        "3839219 / 1000000000"
    ),
    "TaperPrice.middle": (
        "∀ (v p z : ℚ), v * (317832282129 / 167680000000) - 104463 / 65500 * (v * (19190611 / "
        "32000000) + z) ≤ 200 / 199 * (919375 / 1000000000) → z ≤ 211728345 / 1000000000 * v + "
        "72041252 / 1000000000 * (3982 / 1000000) → p ≤ 18364940 / 1000000000000 + v → p ≤ "
        "2315717 / 1000000000"
    ),
    "TaperPrice.large": (
        "∀ (v p z : ℚ), v * (316682331443 / 127142400000) - 1355 / 602 * (v * (19190611 / "
        "32000000) + z) ≤ 200 / 199 * (919375 / 1000000000) → z ≤ 147149749 / 1000000000 * v + "
        "53614582 / 1000000000 * (3982 / 1000000) → p ≤ 18364940 / 1000000000000 + v → p ≤ "
        "1752952 / 1000000000"
    ),
    "WindowMeans.two": ("∀ (x h : ℚ), 0 < h → x ≤ h / 2 + x ^ 2 / (2 * h)"),
    "WindowMeans.four": ("∀ (x h : ℚ), 0 < h → x ≤ 3 * h / 4 + x ^ 4 / (4 * h ^ 3)"),
    "WindowMeans.adaptive": (
        "∀ {n k : ℕ} (w : Fin n → ℚ) (e : Fin n → Fin k → ℚ) (b : Fin k → ℚ) (z : Fin n → ℚ), "
        "(∀ (i : Fin n), 0 ≤ w i) → (∀ (i : Fin n), z i ≤ ∑ j, e i j) → (∀ (j : Fin k), ∑ i, w "
        "i * e i j ≤ b j) → ∑ i, w i * z i ≤ ∑ j, b j"
    ),
    "WindowMeans.residual": (
        "∀ (c y r t v : ℚ), c ≤ 157045 / 1000000 * v → y ≤ 20578655 / 1000000000 * v → r ≤ "
        "83961038 / 1000000000 * v → t ≤ 192600 / 1000000 * v → c + y + r + t ≤ 454184693 / "
        "1000000000 * v"
    ),
    "WindowSigns.localize": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F V] "
        "(H T Z : Submodule F V) (d : ℕ), T ≤ H → Module.finrank F ↥H ≤ Module.finrank F ↥T + "
        "d → Module.finrank F ↥(H ⊓ Z) ≤ Module.finrank F ↥(T ⊓ Z) + d"
    ),
    "WindowSigns.sign": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F V] "
        "(H T Z G : Submodule F V) (d : ℕ) (s : V ≃ₗ[F] V), T ≤ H → Module.finrank F ↥H ≤ "
        "Module.finrank F ↥T + d → Submodule.map s.toLinearMap (T ⊓ Z) ≤ T ⊓ Z → Disjoint G "
        "(Submodule.map s.toLinearMap G) → 2 * Module.finrank F ↥(G ⊓ (H ⊓ Z)) ≤ Module.finrank F ↥(H ⊓ "
        "Z) + d"
    ),
    "WindowSigns.bands": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F V] "
        "{n : ℕ} (H T Z : Submodule F V) (d : ℕ), T ≤ H → Module.finrank F ↥H ≤ Module.finrank "
        "F ↥T + d → Module.finrank F ↥(T ⊓ Z) ≤ 2048 → ∀ (P : Fin n → Submodule F V) (join : "
        "((i : Fin n) → ↥(P i)) →ₗ[F] V), Function.Injective ⇑join → join.range ≤ H ⊓ Z → ∑ i, "
        "Module.finrank F ↥(P i) ≤ 2048 + d"
    ),
    "PairClasses.comparison": (
        "∀ {U M Y : Type} [Fintype U] [Fintype M] [Fintype Y] (w : U → ℝ) (p : M → ℝ) (q : Y → "
        "ℝ), (∀ (u : U), 0 ≤ w u) → ∑ u, w u = 1 → (∀ (i : M), 0 ≤ p i) → ∑ i, p i = 1 → (∀ (j "
        ": Y), 0 ≤ q j) → ∀ (A : U → M → ℂ) (G : U → M → Y → ℂ) (b : Y → Y → ℝ), (∀ (u : U) (i "
        ": M), PrefixPhase.power (A u i) = 1) → (∀ (y z : Y), ∑ u, w u * ∑ i, p i * "
        "PrefixPhase.paired (G u i y) (G u i z) ≤ b y z) → PrefixPhase.power (PrefixPhase.avg "
        "w fun u => PrefixPhase.avg p fun i => A u i * PrefixPhase.avg q (G u i)) ≤ ∑ y, q y * "
        "∑ z, q z * b y z"
    ),
    "PairClasses.square": (
        "∀ {U M : Type} [Fintype U] [Fintype M] (w : U → ℝ) (p : M → ℝ), (∀ (u : U), 0 ≤ w u) "
        "→ ∑ u, w u = 1 → ∀ (a b : U → ℂ) (f g : U → M → ℂ), (∀ (u : U), PrefixPhase.power (a "
        "u) = 1) → (∀ (u : U), PrefixPhase.power (b u) = 1) → ∀ (t : ℝ), 0 ≤ t → ∑ u, w u * "
        "PrefixPhase.power (PrefixPhase.avg p fun i => f u i * (starRingEnd ℂ) (g u i)) ≤ t ^ "
        "2 → ∑ u, w u * ∑ i, p i * PrefixPhase.paired (a u * f u i) (b u * g u i) ≤ t"
    ),
    "SixteenLanes.mixture": (
        "∀ (d w : ℕ → ℕ) (total : ℕ), ∑ i ∈ Finset.range 16, d i ≤ total → w 0 ≤ d 0 → (∀ (i : "
        "ℕ), 1 ≤ i → i ≤ 7 → w i ≤ d i + d (15 - i)) → ∑ i ∈ Finset.range 8, w i ≤ total"
    ),
    "SixteenLanes.total": (
        "∑ j ∈ Finset.range 44, GroupedLoss.price 1456 (SixteenLanes.target (j + 1)) 29 (j + "
        "1) = 49773"
    ),
    "SixteenLanes.select": (
        "∀ {I : Type} [DecidableEq I] (rows : Finset I) (cost : Finset I → ℕ) (scale : ℕ), "
        "rows.card = 44 → Monotone cost → 0 < scale → 2 * cost rows ≤ 99387 * scale → ∃ S ⊆ "
        "rows, S.Nonempty ∧ 58 ≤ 100 * S.card ∧ ∀ i ∈ S, ∀ (r : ℕ), scale * 1456 + cost "
        "(S.erase i) ≤ r + cost S → scale * SixteenLanes.target S.card ≤ r"
    ),
    "SixteenLanes.extraction": (
        "∀ (n d e r : ℚ), 9100 * e ≤ 59 * r → r ≤ 18 * (3322 + 1024 * 40) → n ≤ d + e → (7 * "
        "728 ≤ d + 11 / 30 * e → 16284 + 132 / 86 * n ≤ 91 / 10 * d) ∧ (6 * 785 ≤ d + 11 / 30 "
        "* e → 13364 + 132 / 86 * n ≤ 91 / 10 * d)"
    ),
    "SixteenLanes.finalFee": (
        "∀ (joint x y : ℚ), joint ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * "
        "x ≤ 1089228 → 10 ^ 9 * y ≤ 2294329 → 10 ^ 9 * joint ≤ 3418203"
    ),
    "TruncatedChunks.projected": (
        "∀ {F V W : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F "
        "V] [AddCommGroup W] [_root_.Module F W] (m h : ℕ), h ≤ m → ∀ (S : ℕ → Submodule F V) "
        "(shift : V ≃ₗ[F] V) (p : V →ₗ[F] V) (T : V →ₗ[F] W), S 0 = ⊥ → (∀ i < m, S i ≤ S (i + "
        "1)) → (∀ i < m, ∀ v ∈ S i, shift v ∈ S (i + 1)) → (∀ (i : ℕ), i + 2 ≤ m → ∀ v ∈ S (i "
        "+ 1), shift v ∈ S (i + 1) → v ∈ S i) → (∀ v ∈ S m, T v = 0 → ∃ u ∈ S (m - h), p u = "
        "v) → h * Module.finrank F ↥(S m) ≤ m * Module.finrank F ↥(Submodule.map T (S m))"
    ),
    "TruncatedFaces.split": (
        "∀ {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (p : J → ℝ) (a b : I → J → ℂ), (∀ "
        "(i : I), 0 ≤ w i) → 2 * ∑ i, w i * PrefixPhase.paired (PrefixPhase.avg p (a i)) "
        "(PrefixPhase.avg p (b i)) ≤ ∑ i, w i * ∑ j, ∑ k, p j * p k * PrefixPhase.paired (a i "
        "j) (a i k) + ∑ i, w i * ∑ j, ∑ k, p j * p k * PrefixPhase.paired (b i j) (b i k)"
    ),
    "TruncatedFaces.recenter": (
        "∀ (x y n e j : ℤ), -n + max (-e) 0 + 149 ≤ x → x < n - max e 0 - 148 → -1 ≤ j ∧ j ≤ 1 "
        "→ y = x + e + 99 * j → -n + 50 ≤ y ∧ y ≤ n - 50"
    ),
    "TruncatedFaces.combine": (
        "∀ (p inside outside risk a b cost : ℚ), p ≤ inside + outside + risk → inside ≤ cost * "
        "a → outside ≤ cost * b → 4294967296 * risk ≤ 16 * (409 / 1000 * 16777216 + 300) → p ≤ "
        "cost * (a + b) + 16 * (409 / 1000 * 16777216 + 300) / 4294967296"
    ),
    "TruncatedFaces.third": (
        "∀ (inside outside : ℚ), inside ≤ 97078553473440 / 281474976710656 → outside ≤ 341 / "
        "2048 → (19192 / 32768 * (inside + outside) + 16 * (409 / 1000 * 16777216 + 300) / "
        "4294967296) * (4294967296 / 4294967197) ≤ 325084990 / 10 ^ 9"
    ),
    "ScalarConflict.relation": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F V] (a b : F) (f g : V "
        "→ₗ[F] F), (∀ (x y : V), a • x + b • y = 0 → f x + g y = 0) → ∃ c d, (c ≠ 0 ∨ d ≠ 0) ∧ "
        "(∀ (x : V), a • c • x + b • d • x = 0) ∧ ∀ (x : V), c * f x + d * g x = 0"
    ),
    "ScalarConflict.recompose": (
        "∀ {F : Type} [Field F] {I : Type} [Fintype I] (a b : F) (x y weight : I → F), (∀ (i : "
        "I), a * x i + b * y i = 0) → a * ∑ i, weight i * x i + b * ∑ i, weight i * y i = 0"
    ),
    "ScalarConflict.correct": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F V] (s t : F), t ≠ 0 → ∀ (x "
        ": V), s • x + t • -(s / t) • x = 0"
    ),
    "ScalarConflict.cost": (
        "∀ (p bad : ℚ), p ≤ 2379460 / 10 ^ 9 + 200 / 199 * (701 / 10 ^ 9 + 1000421 / 10 ^ 6 * "
        "bad) → p ≤ 2380165 / 10 ^ 9 + 1000421 / 995000 * bad"
    ),
    "OpeningTranslation.cancel": (
        "∀ {U B : Type} [Fintype U] [DecidableEq B] (value : U → B) (bad : Finset B) (f phase "
        ": U → ℂ) (e : Equiv.Perm U), (∀ (u : U), value (e u) = value u) → (∀ (u : U), phase "
        "(e u) = phase u) → (∀ (u : U), value u ∉ bad → phase u ≠ 1) → (∀ (u : U), value u ∉ "
        "bad → f (e u) = phase u * f u) → ∑ u, f u = ∑ u, if value u ∈ bad then f u else 0"
    ),
    "OpeningTranslation.count": (
        "∀ {U B : Type} [Fintype U] [Fintype B] [AddGroup B] (value : U → B) (bad : Finset B) "
        "(f phase : U → ℂ) (move : B → Equiv.Perm U), (∀ (b : B) (u : U), value ((move b) u) = "
        "b + value u) → ∀ (e : Equiv.Perm U), (∀ (u : U), value (e u) = value u) → (∀ (u : U), "
        "phase (e u) = phase u) → (∀ (u : U), value u ∉ bad → phase u ≠ 1) → (∀ (u : U), value "
        "u ∉ bad → f (e u) = phase u * f u) → (∀ (u : U), (f u).re ≤ 1) → ↑(Fintype.card B) * "
        "(∑ u, f u).re ≤ ↑bad.card * ↑(Fintype.card U)"
    ),
    "OpeningTranslation.loss": (
        "(4294967197 ^ 256 + (9 ^ 146) ^ 7 * 4294967197 ^ 12) * (2 ^ 170) ^ 2 < 4294967197 ^ "
        "256 * 4294967197 ^ 12"
    ),
    "OpeningTranslation.prefixFee": (
        "∀ (p y x bad : ℚ), p ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → y ≤ 614555 / "
        "10 ^ 9 + 1000421 / 10 ^ 6 * bad → x ≤ 1735453 / 10 ^ 9 → p ≤ 2379460 / 10 ^ 9 + "
        "1000421 / 995000 * bad"
    ),
    "PairedPrefix.lift": (
        "∀ {U H T B : Type} [AddCommGroup U] [AddCommGroup H] [AddCommGroup T] [AddCommGroup "
        "B] (h : U →+ H) (t : U →+ T) (b : U →+ B) (first companion correction : H → U), (∀ (z "
        ": H), h (first z) = z) → (∀ (z : H), h (companion z) = 0) → (∀ (z : H), h (correction "
        "z) = 0) → (∀ (z : H), b (first z) = b (companion z)) → (∀ (z : H), b (correction z) = "
        "0) → (∀ (z : H), t (first z) - t (companion z) = t (correction z)) → ∀ (z : H), ∃ u, "
        "h u = z ∧ t u = 0 ∧ b u = 0"
    ),
    "PairedPrefix.uniform": (
        "∀ {U H T B : Type} [AddCommGroup U] [AddCommGroup H] [AddCommGroup T] [AddCommGroup "
        "B] [Fintype U] [Fintype H] (h : U →+ H) (t : U →+ T) (b : U →+ B), (∀ (z : H), ∃ u, h "
        "u = z ∧ t u = 0 ∧ b u = 0) → ∀ (w : T → B → ℝ) (g : H → ℝ), ↑(Fintype.card H) * ∑ u, "
        "w (t u) (b u) * g (h u) = (∑ u, w (t u) (b u)) * ∑ z, g z"
    ),
    "PairedPrefix.layout": (
        "∀ (j k : ℕ), j < 640 → k < 8 → 640 ≤ j + 704 ∧ j + 704 < 1408 ∧ ((j + 704) * 8 + k) / "
        "88 < 128 ∧ ((j + 704) * 8 + k) / 11 < 1024 ∧ ((j + 704) * 8 + k) / 88 = (j * 8 + k) / "
        "88 + 64 ∧ ((j + 704) * 8 + k) % 88 = (j * 8 + k) % 88 ∧ ((j + 704) * 8 + k) / 11 = (j "
        "* 8 + k) / 11 + 512 ∧ ((j + 704) * 8 + k) % 11 = (j * 8 + k) % 11"
    ),
    "FourthAverage.box": (
        "∀ {U H : Type} [AddCommGroup U] [AddCommGroup H] [Fintype U] [Fintype H] (w : U → ℝ) "
        "(p : H → ℝ) (f : U → ℂ), (∀ (u : U), 0 ≤ w u) → ∑ u, w u = 1 → (∀ (u v : U), w u = w "
        "v) → (∀ (i : H), 0 ≤ p i) → ∑ i, p i = 1 → (∀ (i j : H), p i = p j) → ∀ (a b c d : H "
        "→+ U), PrefixPhase.power (PrefixPhase.avg w f) ^ 8 ≤ ∑ i, p i * ∑ j, p j * ∑ k, p k * "
        "∑ l, p l * (PrefixPhase.avg w (AffineMaskRows.derivative (AffineMaskRows.derivative "
        "(AffineMaskRows.derivative (AffineMaskRows.derivative f (a i)) (b j)) (c k)) (d "
        "l))).re"
    ),
    "FourthAverage.localize": (
        "∀ {U H : Type} [AddCommGroup U] [Fintype U] [Fintype H] (w : U → ℝ) (p : H → ℝ) (f : "
        "U → ℂ), (∀ (u : U), 0 ≤ w u) → ∑ u, w u = 1 → (∀ (u v : U), w u = w v) → ∑ i, p i = 1 "
        "→ ∀ (step : H → U), PrefixPhase.power (PrefixPhase.avg w f) ≤ ∑ i, ∑ j, p i * p j * "
        "(PrefixPhase.avg w (AffineMaskRows.derivative f (step i - step j))).re"
    ),
    "LocalStepBudget.mixture": (
        "∀ (total full first second third d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℕ), d₀ + d₁ + d₂ + d₃ + d₄ + "
        "d₅ + d₆ ≤ total → full ≤ d₀ → first ≤ d₁ + d₆ → second ≤ d₂ + d₅ → third ≤ d₃ + d₄ → "
        "full + first + second + third ≤ total"
    ),
    "LocalStepBudget.mixed": (
        "∀ (a b x y r : ℚ), 0 < a → 0 < b → (a + 3 * b) * r ≤ x + 3 * y → r ≤ a / (a + 3 * b) "
        "* (x / a) + 3 * b / (a + 3 * b) * (y / b) ∧ a / (a + 3 * b) + 3 * b / (a + 3 * b) = 1"
    ),
    "LocalStepBudget.total": (
        "∑ j ∈ Finset.range 44, GroupedLoss.price 1968 (LocalStepBudget.target 54 (j + 1)) 54 "
        "(j + 1) = 53702"
    ),
    "LocalStepBudget.twenty": (
        "∀ {I : Type} [DecidableEq I] (rows : Finset I) (cost : Finset I → ℕ) (scale : ℕ), "
        "rows.card = 44 → Monotone cost → 0 < scale → cost rows ≤ 53307 * scale → ∃ S ⊆ rows, "
        "S.Nonempty ∧ 108 ≤ 100 * S.card ∧ ∀ i ∈ S, ∀ (r : ℕ), scale * 1968 + cost (S.erase i) "
        "≤ r + cost S → scale * LocalStepBudget.target 54 S.card ≤ r"
    ),
    "LocalStepBudget.restore": (
        "∀ (v : ℚ), 0 ≤ v → v ≤ max (1 / 2) v ∧ 1 ≤ 2 * max (1 / 2) v ∧ max (1 / 2) v ^ 16 ≤ v "
        "^ 16 + 1 / 65536"
    ),
    "LocalStepBudget.exhaustion": (
        "∀ (joint x y : ℚ), joint ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * "
        "x ≤ 707748 → 10 ^ 9 * y ≤ 397835 → 10 ^ 9 * joint ≤ 1128782"
    ),
    "BitPacketSpan.bounded": (
        "∀ {F I : Type} [Field F] [Fintype I] (p : Polynomial F) (q : I → Polynomial F) (n k : "
        "ℕ), 0 < n → n ≤ k → p.natDegree = n → (∀ (i : I), (q i).natDegree ≤ n) → ∀ (a : "
        "Polynomial F) (b : I → Polynomial F), p * a + ∑ i, q i * b i = 1 → ∀ (t : Polynomial "
        "F), t.natDegree ≤ k + n → ∃ x : Polynomial F, ∃ y : I → Polynomial F, x.natDegree ≤ k ∧ (∀ (i : I), (y i).natDegree ≤ k) ∧ "
        "p * x + ∑ i, q i * y i = t"
    ),
    "CappedEnergy.endpoint": (
        "∀ (K : ℚ → ℚ) (z u cap rate cost : ℚ), 0 < cap → 0 ≤ u → u ≤ cap → cap * K (z + u) ≤ "
        "(cap - u) * K z + u * K (z + cap) → K z ≤ cost → K (z + cap) - rate * cap ≤ cost → K "
        "(z + u) ≤ cost + rate * u"
    ),
    "CappedEnergy.price": (
        "∀ {n m d l : ℕ} (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → "
        "ℚ) (e : Fin d → ℚ), SharedError.comparison w v x y e → ∀ (c : ℚ) (t q : Fin l → ℚ), "
        "(∀ (k : Fin l), 0 ≤ q k) → ∀ (K : ℚ → ℚ) (u : Fin n → ℚ) (cap rate : ℚ), 0 < cap → (∀ "
        "(i : Fin n), 0 ≤ u i ∧ u i ≤ cap) → (∀ (z b : ℚ), 0 ≤ b → b ≤ cap → cap * K (z + b) ≤ "
        "(cap - b) * K z + b * K (z + cap)) → (∀ (i : Fin n), max (K (∑ a, x a i)) (K (∑ a, x "
        "a i + cap) - rate * cap) ≤ AlignedEnergy.bill (fun a => x a i) c t q) → (mean w fun i "
        "=> K (∑ a, x a i + u i)) ≤ (mean v fun j => AlignedEnergy.bill (fun a => y a j) c t "
        "q) + (∑ k, q k) * ∑ a, e a + rate * mean w u"
    ),
    "EnergyChords.event": (
        "∀ (p q t m s a b u v c x y e f z : ℚ), 0 ≤ p → 0 ≤ q → 0 ≤ t → t ≤ 1 → m ≤ (1 - t) * "
        "a + t * b → s ≤ (1 - t) * u + t * v → z ≤ m * p + s * q → 0 ≤ e → 0 ≤ f → min (a * p "
        "+ u * q) c ≤ x → min (b * p + v * q) c ≤ y → a * p + u * q ≤ c + e → b * p + v * q ≤ "
        "c + f → z ≤ (1 - t) * x + t * y + ((1 - t) * e + t * f)"
    ),
    "EnergyChords.affine_price": (
        "∀ (x y t s u r b : ℚ), 0 ≤ t → t ≤ 1 → x ≤ b → y ≤ b + r * u → s ≤ (1 - t) * x + t * "
        "y → s ≤ b + r * (t * u)"
    ),
    "MiddleComparison.factor": (
        "∀ (a b x : ℚ), 0 ≤ a → a ≤ b → a - (b - a) * x - 5 * b * x ^ 2 ≤ multiplier x * (a - "
        "b * x)"
    ),
    "MiddleComparison.lower": (
        "∀ {n : ℕ} (h : Prefix n) (a b r : ℚ), 0 ≤ a → a ≤ b → 0 ≤ r → a - b * h.xD - r ≤ mean "
        "h.raw (proposal h) - credit h → gamma / gap * (a - (b - a) * h.xD - 5 * b * h.xD ^ 2 "
        "- 5 * r) ≤ response h"
    ),
    "QuarterSign.mean_sign": (
        "∀ {n : ℕ} (w : Raw n) (x : Fin n → ℤ) (hit : Fin n → Bool) (flip : Equiv.Perm (Fin "
        "n)), (∀ (i : Fin n), w.mass (flip i) = w.mass i) → (∀ (i : Fin n), hit i = true → (x "
        "(flip i) - x i) % 4 = 2) → (mean w fun i => QuarterSign.phase (x i)) ≤ mean w fun i "
        "=> if hit i = true then 0 else 1"
    ),
    "QuarterSign.count": (
        "∀ (x : Fin 128 → ℤ), ∑ i, QuarterSign.phase (x i) = 128 - ∑ i, QuarterSign.odd (x i) "
        "- 2 * ∑ i, QuarterSign.twice (x i)"
    ),
    "QuarterSign.bound": (
        "∀ {m n : ℕ} (d : Reached m n), OppositePrice.priced d (39 / 8) 148067920243 → 10 ^ 9 "
        "* expected d ≤ 11392924065"
    ),
    "CubeAverage.cube": (
        "∀ {U H : Type} [AddCommGroup U] [AddCommGroup H] [Fintype U] [Fintype H] (w : U → ℝ) "
        "(p : H → ℝ) (f : U → ℂ), (∀ (u : U), 0 ≤ w u) → ∑ u, w u = 1 → (∀ (u v : U), w u = w "
        "v) → (∀ (i : H), 0 ≤ p i) → ∑ i, p i = 1 → (∀ (i j : H), p i = p j) → ∀ (a b c : H →+ "
        "U), PrefixPhase.power (PrefixPhase.avg w f) ^ 4 ≤ ∑ i, p i * ∑ j, p j * ∑ k, p k * "
        "(PrefixPhase.avg w (AffineMaskRows.derivative (AffineMaskRows.derivative "
        "(AffineMaskRows.derivative f (a i)) (b j)) (c k))).re"
    ),
    "CubeAverage.cancellation": (
        "∀ {U : Type} [AddCommGroup U] (f : U → ℂ) (a b c : U), (∀ (x : U), "
        "AffineMaskRows.derivative (AffineMaskRows.derivative f a) b x = 1) → ∀ (x : U), "
        "AffineMaskRows.derivative (AffineMaskRows.derivative (AffineMaskRows.derivative f a) "
        "b) c x = 1"
    ),
    "GroupedLoss.shared": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [FiniteDimensional F V] "
        "(A B C D : Submodule F V), D ≤ A → D ≤ B → Module.finrank F ↥(A ⊔ B ⊔ C) + "
        "Module.finrank F ↥D ≤ Module.finrank F ↥A + Module.finrank F ↥B + Module.finrank F ↥C"
    ),
    "GroupedLoss.mixture": (
        "∀ (d₀ d₁ d₂ d₃ d₄ total full a b c : ℕ), d₀ + d₁ + d₂ + d₃ + d₄ ≤ total → full ≤ d₀ → "
        "a ≤ 2 * d₂ + d₃ → b ≤ d₁ + 2 * d₃ → c + d₃ ≤ d₁ + d₂ + d₄ → 7 * full + 2 * a + 4 * b "
        "+ 3 * c ≤ 7 * total"
    ),
    "GroupedLoss.select": (
        "∀ {I : Type} [DecidableEq I] (U : Finset I) (cost : Finset I → ℕ) (g scale bits : ℕ) "
        "(target : ℕ → ℕ), Monotone cost → cost U < ∑ j ∈ Finset.range U.card, scale * "
        "GroupedLoss.price g (target (j + 1)) bits (j + 1) → ∃ S ⊆ U, S.Nonempty ∧ 2 * bits ≤ "
        "100 * S.card ∧ ∀ i ∈ S, ∀ (r : ℕ), scale * g + cost (S.erase i) ≤ r + cost S → scale "
        "* target S.card ≤ r"
    ),
    "MixedPowers.total": (
        "∑ j ∈ Finset.range 44, GroupedLoss.price (2496 - 32 * 14) (MixedPowers.target 53 (j + "
        "1)) 53 (j + 1) = 70535"
    ),
    "MixedPowers.mixed": (
        "∀ (r₀ r₁ a b numerator denominator : ℚ), denominator = 7 * a + 9 * b → 7 * r₀ + 9 * "
        "r₁ ≥ denominator * numerator → 0 < denominator → 0 < a → 0 < b → numerator ≤ 7 * a / "
        "denominator * (r₀ / a) + 9 * b / denominator * (r₁ / b) ∧ 7 * a / denominator + 9 * b "
        "/ denominator = 1"
    ),
    "MixedPowers.fifteen": (
        "∀ {I : Type} [DecidableEq I] (rows : Finset I) (cost : Finset I → ℕ) (scale : ℕ), "
        "rows.card = 44 → Monotone cost → 0 < scale → 4 * cost rows ≤ 282013 * scale → ∃ S ⊆ "
        "rows, S.Nonempty ∧ 106 ≤ 100 * S.card ∧ ∀ i ∈ S, ∀ (r : ℕ), scale * 2048 + cost "
        "(S.erase i) ≤ r + cost S → scale * MixedPowers.target 53 S.card ≤ r"
    ),
    "MixedPowers.exhaustion": (
        "∀ (joint x y : ℚ), joint ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * "
        "x ≤ 548724 → 10 ^ 9 * y ≤ 406083 → 10 ^ 9 * joint ≤ 977248"
    ),
    "OppositePairs.necessary": (
        "∀ {F : Type} [Field F] (x a b c : F), x + (x + a + b + c) = x + a + b + (x + c) ∧ x + "
        "(x + a + b + c) = x + a + c + (x + b) ∧ x + (x + a + b + c) = x + b + c + (x + a) ∧ x "
        "+ (x + a + b) + (x + a + c) + (x + b + c) = x + a + b + c + (x + c) + (x + b) + (x + "
        "a)"
    ),
    "OppositePairs.sufficient": (
        "∀ {F : Type} [Field F] (x y z w r s t u : F), (2 : F) ≠ 0 → x + r = y + s → x + r = z + t → "
        "x + r = w + u → x + y + z + w = r + s + t + u → ∃ a b c, y = x + a + b ∧ z = x + a + "
        "c ∧ w = x + b + c ∧ r = x + a + b + c ∧ s = x + c ∧ t = x + b ∧ u = x + a"
    ),
    "OppositePairs.residual": (
        "∀ (g m₀ m₁ m₂ m₃ w x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ), x₀ + y₀ = g + m₀ → x₁ + y₁ = g + m₁ "
        "→ x₂ + y₂ = g + m₂ → x₃ + y₃ = g + m₃ → x₀ + x₁ + x₂ + x₃ - (y₀ + y₁ + y₂ + y₃) = w → "
        "x₃ = (w + m₀ + m₁ + m₂ + m₃) / 2 + 2 * g - x₀ - x₁ - x₂"
    ),
    "CappedGroups.identity": ("∀ (x t : ℚ), max (x - t) 0 = x - t + max (t - x) 0"),
    "CappedGroups.interpolation": (
        "∀ (x a b t w : ℚ), 0 ≤ w → w ≤ 1 → x = w * a + (1 - w) * b → max (t - x) 0 ≤ w * max "
        "(t - a) 0 + (1 - w) * max (t - b) 0"
    ),
    "CappedGroups.hinge": (
        "∀ (v e x t h : ℚ), x ≤ v + e → 0 ≤ e → 0 ≤ h → v - t ≤ h → max (x - t) 0 ≤ h + e"
    ),
    "CappedGroups.subset": (
        "∀ {n : ℕ} (x t : Fin n → ℚ) (s : Finset (Fin n)) (m c k : ℚ), 0 < m → m * ∑ i, max (x "
        "i - t i) 0 ≤ k → ∑ i ∈ s, min (x i) (t i) + 1 / m ≤ c → 1 + m * (∑ i ∈ s, x i - c) ≤ "
        "k"
    ),
    "CappedGroups.price": (
        "∀ (joint k z : ℚ), 10 ^ 9 * k ≤ 208194 → joint ≤ 2307 / 10 ^ 9 + k + 200 / 199 * (1 / "
        "65536 + 1000421 / 10 ^ 6 * z) → 10 ^ 9 * joint ≤ 225837 + 10 ^ 9 * (1000421 / 995000) "
        "* z"
    ),
    "CappedGroups.sufficient": (
        "∀ (joint k z : ℚ), 10 ^ 9 * k ≤ 208194 → joint ≤ 2307 / 10 ^ 9 + k + 200 / 199 * (1 / "
        "65536 + 1000421 / 10 ^ 6 * z) → 10 ^ 9 * z ≤ 3753712 → joint ≤ 1 / 250"
    ),
    "ExhaustionMass.tail": (
        "∀ {n : ℕ} (w : Raw n) (u x : Fin n → ℚ) (t : ℚ), (∀ (i : Fin n), 0 ≤ u i) → (∀ (i : "
        "Fin n), u i ≤ 1) → (mean w fun i => u i * x i) ≤ t * mean w u + mean w fun i => max "
        "(x i - t) 0"
    ),
    "ExhaustionMass.charge": (
        "∀ (v w t e c : ℚ), c ≤ t * v + e → w ≤ v → 0 < w → 0 ≤ e → c ≤ (t + e / w) * v"
    ),
    "ExhaustionMass.finish": (
        "∀ (v w b q t a e c h : ℚ), q * v ≤ e + a * (b * v + c) → (w < v → c ≤ t * v) → 0 < q "
        "- a * (b + t) → 0 ≤ a → e ≤ (q - a * (b + t)) * w → h ≤ 1 / 250 - w + v → h ≤ 1 / 250"
    ),
    "JointProjection.mixed": (
        "∀ (D U w₁ w₂ w₃ v₁ v₂ v₃ t : ℕ), w₁ + w₂ + w₃ ≤ D → v₁ + v₂ + v₃ ≤ U → D < 3 * w₁ ∧ U "
        "< 3 * (v₁ + t) ∨ U + 6 * t < 3 * v₁ → D < 3 * w₂ ∧ U < 3 * (v₂ + t) ∨ U + 6 * t < 3 * "
        "v₂ → D < 3 * w₃ ∧ U < 3 * (v₃ + t) ∨ U + 6 * t < 3 * v₃ → False"
    ),
    "WidthRank.residual": (
        "∀ {F E Z M : Type} [Field F] [AddCommGroup E] [_root_.Module F E] [FiniteDimensional "
        "F E] [AddCommGroup Z] [_root_.Module F Z] [AddCommGroup M] [_root_.Module F M] "
        "[FiniteDimensional F Z] (W : Submodule F E) (recompose : E →ₗ[F] Z) (masks : "
        "Submodule F Z) (low : E →ₗ[F] M), Module.finrank F ↥(Submodule.map low (W ⊓ "
        "Submodule.comap recompose masks)) + Module.finrank F ↥(Submodule.map recompose W) ≤ "
        "Module.finrank F ↥W + Module.finrank F ↥masks"
    ),
    "GuardPoint.exceptional": (
        "∀ {I : Type} (r : I → ℕ) (t h d : ℕ), (∀ (i j : I), i ≠ j → d ≤ r i + r j) → 2 * t ≤ "
        "d → h ≤ t → ∀ {i : I}, r i < h → ∀ (j : I), i ≠ j → h ≤ r j ∧ d + 1 ≤ h + r j"
    ),
    "GuardPoint.root": (
        "∀ {F : Type} [Field F] (u v x : F), u * (1 - x) + v * x = 0 → u ≠ 0 ∨ v ≠ 0 → u ≠ v ∧ "
        "x = u / (u - v)"
    ),
    "GuardPoint.mean": (
        "∀ {I : Type} [Fintype I] (mass zeros zero split : I → ℚ) (q loss : ℚ), (∀ (i : I), 0 "
        "≤ mass i) → ∑ i, mass i = 1 → (∀ (i : I), q * zeros i ≤ 1 + 110 / q + (q - 1) * zero "
        "i + 12 * split i) → q * ∑ i, mass i * zeros i - (1 - loss) ≤ 110 / q + loss + (q - 1) "
        "* ∑ i, mass i * zero i + 12 * ∑ i, mass i * split i"
    ),
    "GuardPoint.projected": (
        "∀ (lost h z outside cells : ℕ), z ≤ 256 * (64 - lost) + 128 * 9 → 128 * outside + z ≤ "
        "32768 → h ≤ z + 11 * (64 - lost) + outside + 320 → lost ≤ 21 → 8 * 256 * (21 - lost) "
        "≤ cells + h → 8 * 3041 ≤ cells + 8 * 224 * lost"
    ),
    "OverlapRows.totals": (
        "∑ j ∈ Finset.range 44, OverlapRows.quota 3041 832 55 (j + 1) = 103995 ∧ ∑ j ∈ "
        "Finset.range 44, OverlapRows.quota 2800 608 50 (j + 1) = 95241"
    ),
    "OverlapRows.charge": (
        "∀ (w k u price direct fixed : ℕ), 8 * 1280 ≤ 8 * w + price → 8 * (1280 + u) ≤ 16 * w "
        "+ price → fixed ≤ 16 * w + price → k = 0 ∧ direct = 0 ∨ k = 1 ∧ direct ≤ 8 * 1280 ∨ k "
        "= 2 ∧ direct ≤ max fixed (8 * (1280 + u)) → direct ≤ 8 * w * k + price"
    ),
    "OverlapRows.threshold": (
        "∀ (g w bits n k d h charge rank : ℕ), 0 < n → 8 * 1280 ≤ 8 * w + charge → 8 * w * k + "
        "10 * d + 256 * (h - 14) + charge < 8 * OverlapRows.quota g w bits n → (k ≤ 2 → 8 * g "
        "≤ rank + 256 * h + 10 * d + 8 * w * k + charge) → 2 * bits ≤ 100 * n ∧ k ≤ 2 ∧ 8 * "
        "(32000 * bits + 8) ≤ rank * AffineMaskBudget.gain n"
    ),
    "OverlapRows.select": (
        "∀ {I : Type} [DecidableEq I] (U : Finset I) (K D : Finset I → ℕ) (h price : I → ℕ) (g "
        "w bits : ℕ), Monotone K → Monotone D → (∀ i ∈ U, 8 * 1280 ≤ 8 * w + price i) → "
        "OverlapRows.cost K D h price w U < 8 * ∑ j ∈ Finset.range U.card, OverlapRows.quota g "
        "w bits (j + 1) → ∃ S ⊆ U, S.Nonempty ∧ ∀ i ∈ S, 2 * bits ≤ 100 * S.card ∧ K S - K "
        "(S.erase i) ≤ 2 ∧ ∀ (rank : ℕ), 8 * g ≤ rank + 256 * h i + 10 * (D S - D (S.erase i)) "
        "+ 8 * w * (K S - K (S.erase i)) + price i → 8 * (32000 * bits + 8) ≤ rank * "
        "AffineMaskBudget.gain S.card"
    ),
    "ReducedPrice.lower": (
        "∀ (a b c d r s t : ℚ), 0 ≤ c → 0 ≤ d → (∀ (y : ℚ), s * y + t ≤ a + b * y + c * y ^ 2 "
        "+ d * y ^ 6) → ReducedPrice.slope b c (r ^ 2 * d) (-r) ≤ s → s ≤ ReducedPrice.slope b "
        "c (r ^ 2 * d) r → ∀ (x : ℚ), s * x + t ≤ ReducedPrice.quartic a b c (r ^ 2 * d) x"
    ),
    "ReducedPrice.nine": (
        "∀ (joint x y : ℚ), joint ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * "
        "x ≤ 548724 → 10 ^ 9 * y ≤ 387439 → 10 ^ 9 * joint ≤ 958510"
    ),
    "ReducedPrice.ten": (
        "∀ (joint x y : ℚ), joint ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * "
        "x ≤ 548724 ∧ 10 ^ 9 * y ≤ 570439 ∨ 10 ^ 9 * x ≤ 805402 ∧ 10 ^ 9 * y ≤ 642984 ∨ 10 ^ 9 "
        "* x ≤ 805402 ∧ 10 ^ 9 * y ≤ 1422541 → 10 ^ 9 * joint ≤ 2256782"
    ),
    "BoundedReads.holder": (
        "∀ {I A J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype A] [Nonempty A] "
        "(p : J → A → ℝ), (∀ (j : J) (a : A), 0 < p j a) → (∀ (j : J), ∑ a, p j a = 1) → ∀ (js "
        ": List J) (x : J → A) (s : J → Finset I) (n : ℕ), n ≠ 0 → (∀ (j : J), (s j).card = n) "
        "→ ∀ (f : I → (J → A) → ℝ), (∀ (i : I) (y : J → A), 0 < f i y) → (∀ (j : J), ∀ i ∉ s "
        "j, ∀ (y : J → A) (a : A), f i (Function.update y j a) = f i y) → "
        "BoundedReads.integrate p js (fun y => ∏ i, f i y) x ≤ ∏ i, BoundedReads.integrate p "
        "js (fun y => f i y ^ n) x ^ (n : ℝ)⁻¹"
    ),
    "EventSegments.combine": (
        "∀ {I K J : Type} [Fintype I] [Fintype K] (w x : I → ℚ) (z slope bill : K → ℚ) (cap "
        "rate : J → ℚ), (∀ (i : I), 0 ≤ w i) → (∀ (i : I), 0 ≤ x i) → (∀ (k : K), 0 ≤ z k) → "
        "(∀ (k : K), 0 ≤ slope k) → (∀ (j : J), 0 < rate j) → (∀ (k : K), ∃ j, ∑ i, "
        "EventSegments.tail w x (z k) i * x i ≤ cap j ∧ ∑ i, EventSegments.tail w x (z k) i * "
        "x i ≤ rate j * ∑ i, EventSegments.tail w x (z k) i) → (∀ (k : K) (j : J), cap j * max "
        "(rate j - z k) 0 / rate j ≤ bill k) → ∑ i, w i * ∑ k, slope k * max (x i - z k) 0 ≤ ∑ "
        "k, slope k * bill k"
    ),
    "MaskConditioning.freeze": (
        "∀ {I B M : Type} [Fintype I] [Fintype B] [Fintype M] (w : I → ℝ) (u : B → ℝ) (p : B → "
        "M → ℝ) (g : I → B → M → ℂ) (charge : B → M → M → ℝ), (∀ (i : I), 0 ≤ w i) → (∀ (b : "
        "B), 0 ≤ u b) → ∑ b, u b = 1 → (∀ (b : B) (m : M), 0 ≤ p b m) → (∀ (b : B) (m n : M), "
        "∑ i, w i * PrefixPhase.paired (g i b m) (g i b n) ≤ charge b m n) → ∑ i, w i * "
        "PrefixPhase.power (PrefixPhase.avg u fun b => PrefixPhase.avg (p b) (g i b)) ≤ ∑ b, u "
        "b * ∑ m, ∑ n, p b m * p b n * charge b m n"
    ),
    "PositiveSixth.majorant": (
        "∀ (c t : ℚ), 0 ≤ c → max t 0 ^ 6 ≤ PositiveSixth.envelope c t"
    ),
    "FractionalPrice.price": (
        "∀ (s r z a b x m k f : ℚ), s ≤ r + z + a * x → b ≤ a → 0 < b → 0 < m → k ≤ 1 → 1 + m "
        "* x ≤ k → m * z ≤ b * f → s ≤ r + b / m * (k - 1 + f)"
    ),
    "FractionalPrice.weighted": (
        "∀ {n : ℕ} (w : Raw n) (v u q y f : Fin n → ℚ) (r k t δ h : ℚ), 0 ≤ k → 0 < t → 0 ≤ δ "
        "→ (∀ (i : Fin n), 0 ≤ u i) → (∀ (i : Fin n), 0 ≤ f i) → mean w u ≤ h → (∀ (i : Fin "
        "n), v i + u i * f i ≤ u i + f i) → (δ < mean w u → r * mean w u ≤ mean w fun i => u i "
        "* q i) → ((mean w fun i => u i * q i) ≤ mean w fun i => u i * y i) → (∀ (i : Fin n), "
        "0 < u i → y i ≤ r + t * (k - 1 + f i)) → mean w v ≤ δ + k * h + mean w f"
    ),
    "FractionalPrice.transfer": (
        "∀ (selected x f δ mass factor cap k : ℚ), 0 ≤ k → 0 ≤ factor → factor * mass ≤ 1 → "
        "factor ≤ cap → 0 ≤ δ + f → x ≤ δ + k * mass + f → selected ≤ factor * x → selected ≤ "
        "k + cap * (δ + f)"
    ),
    "HistoryEnvelope.response": (
        "∀ {n : ℕ} (w : Raw n) (u v : Fin n → ℚ) (q a z : ℚ), (∀ (i : Fin n), 0 ≤ v i) → (∀ (i "
        ": Fin n), u i ≤ 1) → (mean w u * (q - a * z) ≤ mean w fun i => u i * v i) → mean w u "
        "* (q - a * z) ≤ mean w v"
    ),
    "HistoryEnvelope.interval": (
        "∀ (p k y g x z : ℚ), p ≤ 1 → y ≤ k → 0 ≤ z → (y + z < 1 → 0 < g ∧ p * g ≤ x ∧ x ≤ (y "
        "+ z) * g) → p ≤ min 1 k + z"
    ),
    "HistoryEnvelope.scale": (
        "∀ (p x q a b r s c t d k : ℚ), 0 < d → 0 ≤ a → 0 ≤ p → p * (q - a * (b + r + c)) ≤ x "
        "→ d = q - a * (b + s + t) → a * (c - t) ≤ d * k → p ≤ x / d + p * (k + a * max (r - "
        "s) 0 / d)"
    ),
    "HistoryEnvelope.transfer": (
        "∀ (p w x k z d f t δ : ℚ), 0 ≤ k → 0 ≤ z → 0 ≤ δ + x / d → 0 ≤ f → f ≤ t → f * p ≤ 1 "
        "→ p ≤ x / d + p * (k + z) → w ≤ f * (δ + p) → w ≤ 1 → w ≤ min 1 k + t * (δ + x / d) + "
        "z"
    ),
    "AffineMaskBudget.select": (
        "∀ {I : Type} [DecidableEq I] (U : Finset I) (K D : Finset I → ℕ) (h : I → ℕ), U.card "
        "= 44 → K U ≤ 64 → D U ≤ 2047 → ∑ i ∈ U, 4 * (h i - 14) ≤ 64 → Monotone K → Monotone D "
        "→ ∃ S ⊆ U, S.Nonempty ∧ ∀ i ∈ S, ∀ (g rank : ℕ), 3057 ≤ g → g ≤ rank + 32 * h i + 10 "
        "* (128 * (K S - K (S.erase i)) + (D S - D (S.erase i))) → 2 ≤ S.card ∧ 2720008 ≤ rank "
        "* AffineMaskBudget.gain S.card"
    ),
    "AffineMaskRows.parallelogram": (
        "∀ {A : Type} [AddCommGroup A] [Fintype A] (p : A → ℝ), (∀ (a : A), 0 ≤ p a) → ∑ a, p "
        "a = 1 → (∀ (a b : A), p a = p b) → ∀ (f tilt : A → ℂ), (∀ (h : A), ∃ c, "
        "PrefixPhase.power c = 1 ∧ ∀ (x : A), AffineMaskRows.derivative tilt h x = c) → "
        "PrefixPhase.power (PrefixPhase.avg p fun x => f x * tilt x) ^ 2 ≤ ∑ h, p h * "
        "PrefixPhase.power (PrefixPhase.avg p (AffineMaskRows.derivative f h))"
    ),
    "AffineMaskRows.rows": (
        "∀ {I : Type} [DecidableEq I] (cost : Finset I → ℕ) (price : ℕ → ℕ) (U : Finset I), "
        "cost U < ∑ j ∈ Finset.range U.card, price (j + 1) → ∃ S ⊆ U, S.Nonempty ∧ ∀ i ∈ S, "
        "cost S < cost (S.erase i) + price S.card"
    ),
    "AffineMaskRows.eliminate": (
        "∀ {F V E W : Type} [Field F] [AddCommGroup V] [_root_.Module F V] [AddCommGroup E] "
        "[_root_.Module F E] [FiniteDimensional F E] [AddCommGroup W] [_root_.Module F W] "
        "[FiniteDimensional F W] (Γ : Submodule F V) (allRows : V →ₗ[F] E) (pivots : E →ₗ[F] "
        "W), Module.finrank F ↥(Submodule.map allRows Γ) ≤ Module.finrank F ↥(Submodule.map "
        "allRows Γ ⊓ pivots.ker) + Module.finrank F W"
    ),
    "BoundaryShift.cokernel": (
        "∀ {F B Q : Type} [Field F] [AddCommGroup B] [_root_.Module F B] [AddCommGroup Q] "
        "[_root_.Module F Q] [FiniteDimensional F Q] (b : B →ₗ[F] Q) (Y : Q →ₗ[F] Q) (D : B "
        "→ₗ[F] B) (low : Submodule F B), D.range ≤ low → (∀ (x : B), b x = -(b (D x) + Y (b (D "
        "x)))) → (∀ (S : Submodule F Q), b.range ≤ S → (∀ y ∈ S, Y y ∈ S) → S = ⊤) → "
        "Submodule.map b low = ⊤"
    ),
    "BoundaryShift.absorb": (
        "∀ {F B Q : Type} [Field F] [AddCommGroup B] [_root_.Module F B] [AddCommGroup Q] "
        "[_root_.Module F Q] [FiniteDimensional F Q] [FiniteDimensional F B] (f : B →ₗ[F] Q) "
        "(S : Submodule F B) (W : Submodule F Q), Module.finrank F B = Module.finrank F Q → "
        "f.range ⊔ W = ⊤ → Submodule.map f S ≤ W → Module.finrank F ↥S ≤ Module.finrank F ↥W"
    ),
    "BoundaryShift.blockSix": (
        "∀ (z overlap common rank : ℕ), z ≤ 17408 → 128 * overlap + z ≤ 32768 → common ≤ z + "
        "704 + overlap + 320 → 8 * (21 * 256) ≤ 8 * rank + common → 3057 ≤ rank"
    ),
    "ScaledLine.support": (
        "∀ {n : ℕ} (w v e f : Fin n → ℚ) (l m a b r c p α : ℚ), 0 ≤ m → m ≤ 44 → 0 ≤ α → α ≤ 1 "
        "→ ∑ i, w i ≤ 1 → l + m * α * a ≤ p → c ≤ ∑ i, (v i + e i) → (∀ (i : Fin n), 0 ≤ e i) "
        "→ (∀ (i : Fin n), w i * (l + m * α * a) + m * α * v i ≤ f i) → l + m * (α * (b + c + "
        "r)) ≤ p * (1 - ∑ i, w i) + ∑ i, (f i + 44 * e i) + 44 * α * max 0 (b + r - a)"
    ),
    "ScaledLine.eight": (
        "∀ (joint x y : ℚ), 10 ^ 9 * x ≤ 548724 → 10 ^ 9 * y ≤ 333996 → joint ≤ 2307 / 10 ^ 9 "
        "+ 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * joint ≤ 904799"
    ),
    "ScaledLine.seven": (
        "∀ (joint x y : ℚ), 10 ^ 9 * x ≤ 548724 → 10 ^ 9 * y ≤ 311648 → joint ≤ 2307 / 10 ^ 9 "
        "+ 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * joint ≤ 882338"
    ),
    "RetryIntervals.endpoints": (
        "∀ (l u p g h d : ℝ), 0 < l → l < u → l ≤ p → p ≤ u → 0 ≤ g → l * h ≤ d + g * Real.log "
        "l → u * h ≤ d + g * Real.log u → p * h ≤ d + g * Real.log p"
    ),
    "RetryIntervals.combine": (
        "∀ (p δ outside cost unit : ℝ), 0 < unit → p ≤ δ + outside → 0 ≤ δ → 0 ≤ cost → (δ < p "
        "→ p * unit ≤ cost) → p ≤ δ + min outside (cost / unit)"
    ),
    "SquareTangent.tangent": (
        "∀ (a b c d x t m : ℚ), 0 < SquareTangent.cubic a b c d t → 0 < m → 0 ≤ d → m * "
        "SquareTangent.cubic a b c d t = 40 * (b + 2 * c * t + 3 * d * t ^ 2) → 0 ≤ c + d * (3 "
        "* t - 20 / m) → 1 + m * ((x - t) / 20) ≤ (SquareTangent.cubic a b c d x / "
        "SquareTangent.cubic a b c d t) ^ 2"
    ),
    "SquareTangent.covered": (
        "∀ {n : ℕ} (w v e f : Fin n → ℚ) (m c C p : ℚ), 0 ≤ m → m ≤ 44 → ∑ i, w i ≤ 1 → 1 - m "
        "* c ≤ p → C ≤ ∑ i, (v i + e i) → (∀ (i : Fin n), 0 ≤ e i) → (∀ (i : Fin n), w i * (1 "
        "- m * c) + m * v i ≤ f i) → c ≤ C → 1 ≤ p * (1 - ∑ i, w i) + ∑ i, (f i + 44 * e i)"
    ),
    "SquareTangent.restrict": (
        "∀ {n : ℕ} (w : Raw n) (z u y : Fin n → ℚ) (r δ : ℚ), (∀ (i : Fin n), 0 ≤ u i) → (δ < "
        "mean w u → r * mean w u < mean w fun i => u i * z i) → ((mean w fun i => u i * z i) ≤ "
        "mean w fun i => u i * y i) → (∀ (i : Fin n), 0 < u i → y i ≤ r) → mean w u ≤ δ"
    ),
    "SquareTangent.joint": (
        "∀ (joint k : ℚ), 10 ^ 9 * k ≤ 466044 → joint ≤ 2307 / 10 ^ 9 + k + 200 / 199 * (1 / "
        "65536) → 10 ^ 9 * joint ≤ 483687"
    ),
    "SquareTangent.sufficient": (
        "∀ (joint k z : ℚ), 10 ^ 9 * k ≤ 466044 → joint ≤ 2307 / 10 ^ 9 + k + 200 / 199 * (1 / "
        "65536 + 1000421 / 10 ^ 6 * z) → 10 ^ 9 * z ≤ 3497259 → joint ≤ 1 / 250"
    ),
    "FinitePopulation.recurrence": (
        "∀ {ι : Type} [DecidableEq ι] (v : ι → ℝ) (s : Finset ι) (k : ℕ) (a : ℝ), (∀ i ∈ s, ∀ "
        "j ∈ s, i ≠ j → a ≤ FinitePopulation.total v ((s.erase i).erase j) k) → ↑s.card * (↑k "
        "+ 2) * FinitePopulation.total v s (k + 2) ≤ ((↑s.card - (↑k + 1)) * ∑ i ∈ s, v i) * "
        "FinitePopulation.total v s (k + 1) - a * (↑s.card * ∑ i ∈ s, v i * v i - (∑ i ∈ s, v "
        "i) ^ 2)"
    ),
    "FinitePopulation.upper": (
        "∀ {ι : Type} [DecidableEq ι] (v : ι → ℝ) (s : Finset ι) (k : ℕ), (∀ i ∈ s, 0 ≤ v i) → "
        "↑s.card * (↑k + 1) * FinitePopulation.total v s (k + 1) ≤ ((↑s.card - ↑k) * ∑ i ∈ s, "
        "v i) * FinitePopulation.total v s k"
    ),
    "FinitePopulation.lower": (
        "∀ {ι : Type} [DecidableEq ι] (v : ι → ℝ) (s : Finset ι) (k : ℕ), (∀ i ∈ s, 1 ≤ v i) → "
        "(↑s.card - ↑k) * FinitePopulation.total v s k ≤ (↑k + 1) * FinitePopulation.total v s "
        "(k + 1)"
    ),
    "FinitePopulation.pair": (
        "∀ {ι : Type} [DecidableEq ι] (v : ι → ℝ) (s : Finset ι) (k : ℕ) {i j : ι}, i ∈ s → j "
        "∈ s → j ≠ i → (∀ t ∈ s, 1 ≤ v t) → ∀ (c : ℝ), ∑ t ∈ (s.erase i).erase j, v t ≤ 124 * "
        "c → s.card = 126 → k ≤ 29 → (↑k + 1) * (125 - ↑k) * FinitePopulation.total v s (k + "
        "1) ≤ ((125 - ↑k) * (124 - ↑k) * c + (↑k + 1) * (125 - ↑k) * (v i + v j) + (↑k + 1) * "
        "↑k * (v i * v j)) * FinitePopulation.total v ((s.erase i).erase j) k"
    ),
    "FinitePopulation.penalty": (
        "∀ {ι : Type} [DecidableEq ι] (v : ι → ℝ) (s : Finset ι) (k : ℕ) (a g : ℝ), s.card = "
        "126 → k ≤ 29 → 0 ≤ a → 0 ≤ g → (∀ t ∈ s, 1 ≤ v t) → (∀ t ∈ s, v t ≤ 1 + g) → ∑ t ∈ s, "
        "v t ≤ 126 * (1 + a) → 126 * (↑k + 2) * FinitePopulation.total v s (k + 2) ≤ ((125 - "
        "↑k) * ∑ i ∈ s, v i) * FinitePopulation.total v s (k + 1) - (↑k + 1) * (125 - ↑k) * "
        "FinitePopulation.total v s (k + 1) / FinitePopulation.denom (↑k) a g * (126 * ∑ i ∈ "
        "s, v i * v i - (∑ i ∈ s, v i) ^ 2)"
    ),
    "PriceScale.transfer": (
        "∀ (p d a x y c b r : ℚ), 0 ≤ p → 0 < b → b * d ≤ r - c → p * r ≤ p * (c + b * a * x) "
        "+ b * y → p * (d - a * x) ≤ y"
    ),
    "PriceScale.merge": (
        "∀ (l m d r a α c v z : ℚ), 0 ≤ α → l + m * a + m * c ≤ v → (1 - α) * l + m * α * (d + "
        "r - a) ≤ z → l + m * (α * (d + c + r)) ≤ α * v + z"
    ),
    "PriceScale.select": (
        "∀ {ι : Type} (s : Finset ι) (hs : s.Nonempty) (α x y z : ι → ℚ) (p k t : ℚ), p ≤ 1 → "
        "0 ≤ k → 0 ≤ t → (∀ i ∈ s, α i ≤ t) → (∀ i ∈ s, p ≤ x i + y i) → (∀ i ∈ s, y i ≤ α i * "
        "k + z i) → (∀ i ∈ s, 0 ≤ x i + z i) → p ≤ min 1 (t * k) + min 1 (s.inf' hs fun i => x "
        "i + z i)"
    ),
    "PriceScale.scale": (
        "∀ (x e k l t : ℚ), 0 ≤ t → t ≤ 1 → x + e ≤ k → e ≤ l → t * x + e ≤ t * k + (1 - t) * "
        "l"
    ),
    "PriceScale.sufficient": (
        "∀ {n : ℕ} (w : Raw n) (p f g : Fin n → ℚ), ∀ joint ≤ 2307 / 10 ^ 9 + 200 / 199 * (1 / "
        "65536 + mean w p), (∀ (i : Fin n), p i ≤ f i + g i) → 10 ^ 9 * mean w f ≤ 742297 → 10 "
        "^ 9 * mean w g ≤ 3220148 → joint ≤ 1 / 250"
    ),
    "ColumnPartners.replace": (
        "∀ {n : ℕ} (e p : Fin n → ℚ) (b c s h r limit : ℚ), 0 < (n : ℚ) → 0 ≤ c → s ≤ limit + ∑ i, "
        "e i → (∀ (i : Fin n), b + c * (limit + ↑n * e i - s) ≤ h + ↑n * r * p i) → b ≤ h + r "
        "* ∑ i, p i"
    ),
    "ColumnPartners.center": (
        "∀ {n : ℕ} (p : Fin n → ℚ) (h r v : ℚ), h + r * ∑ i, p i = v + (h + (r * ↑n - 1) * v) "
        "+ r * ∑ i, (p i - v)"
    ),
    "ColumnPartners.weights": (
        "∀ {n : ℕ} (w v e f : Fin n → ℚ) (l m a b c p σ : ℚ), 0 ≤ m → m ≤ 44 → 0 ≤ σ → σ * ∑ "
        "i, w i ≤ 1 → σ * b ≤ a → l + m * a ≤ p → c ≤ ∑ i, (v i + e i) → (∀ (i : Fin n), 0 ≤ e "
        "i) → (∀ (i : Fin n), w i * (l + m * a) + m * v i ≤ f i) → l + m * (σ * (b + c)) ≤ p * "
        "(1 - σ * ∑ i, w i) + σ * ∑ i, (f i + 44 * e i)"
    ),
    "ColumnPartners.localize": (
        "∀ (d a b : ℕ), d ≤ 6 → a + b ≤ d → b ≤ 5 ∨ b = 6 ∧ a = 0"
    ),
    "ColumnPartners.budget": (
        "∀ (joint x y : ℚ), joint ≤ 2306 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * "
        "x ≤ 788861 → (10 ^ 9 * y ≤ 2022503 → 10 ^ 9 * joint ≤ 2843133) ∧ (10 ^ 9 * y ≤ "
        "2771649 → 10 ^ 9 * joint ≤ 3596044) ∧ (10 ^ 9 * y ≤ 2696001 → 10 ^ 9 * joint ≤ "
        "3520016)"
    ),
    "CyclicPrices.roots": (
        "∀ {n : ℕ} (w : ℝ) (ω : ℂ), IsPrimitiveRoot ω n → CyclicPrices.tilted w fun (i : Fin n) => ↑w * "
        "ω ^ i.val"
    ),
    "CyclicPrices.charge": (
        "∀ {n : ℕ} {Ω : Type} [Fintype Ω] (z : Fin n → ℂ) (w : ℝ) (p : Ω → ℝ) (x : Ω → "
        "ℤ), 0 < n → 1 ≤ w → (∀ (i : Fin n), z i ≠ 0) → CyclicPrices.tilted w z → (∀ (a : Ω), "
        "0 ≤ p a) → ↑n * ∑ a, p a * (CyclicPrices.step (x a - 496) + CyclicPrices.step (x a - "
        "529)) ≤ ∑ i, ‖CyclicPrices.kernel n (z i)‖ * ‖∑ a, ↑(p a) * z i ^ x a‖"
    ),
    "CyclicPrices.geometric": (
        "∀ {n : ℕ} (z : ℂ) (u : ℝ), 0 ≤ u → u ≤ 1 → z⁻¹ ^ n = ↑u → ‖CyclicPrices.kernel n z‖ * "
        "‖1 - z⁻¹‖ ≤ ‖z ^ (-496 : ℤ)‖ * ‖1 + z ^ (-33 : ℤ)‖"
    ),
    "JointProjection.compatible": (
        "∀ {F E A : Type} [Field F] [AddCommGroup E] [_root_.Module F "
        "E] [FiniteDimensional F E] [AddCommGroup A] [_root_.Module F A] (S "
        "T V : Submodule F E) (forget : E →ₗ[F] A), S ≤ V → T ≤ V → S ≤ forget.ker → "
        "Module.finrank F ↥S + Module.finrank F ↥(Submodule.map forget T) ≤ Module.finrank F "
        "↥V"
    ),
    "RotationScale.pass": (
        "∀ (p d a x y : ℚ), 0 ≤ p → 0 ≤ d → p * (997296 / 10 ^ 6 - 8 / 1000 - 832 / 1000 * d - "
        "832 / 1000 * a * x) ≤ 832 / 1000 * y → p * (997296 / 10 ^ 6 - d - a * (839 / 1000 * "
        "x)) ≤ 839 / 1000 * y"
    ),
    "RotationScale.merge": (
        "∀ (l m b r a u c v z : ℚ), u * (l + m * a) + m * c ≤ v → (1 - 839 / 1000 * u) * l + m "
        "* (839 / 1000 * (b + r - u * a)) ≤ z → l + m * (839 / 1000 * (b + c + r)) ≤ 839 / "
        "1000 * v + z"
    ),
    "RotationScale.surrogate": (
        "∀ (y cost : ℚ), y ≤ 1 → 606 ≤ cost → 512 + 832 / 1000 * y ≤ cost"
    ),
    "RotationScale.mass": (
        "∀ (x e k l : ℚ), x + e ≤ k → e ≤ l → 839 / 1000 * x + e ≤ 839 / 1000 * k + 161 / 1000 "
        "* l"
    ),
    "RotationScale.combine": (
        "∀ {n : ℕ} (w : Raw n) (p x y k z : Fin n → ℚ), ∀ joint ≤ 2306 / 10 ^ 9 + 200 / 199 * "
        "(1 / 65536 + mean w p), (∀ (i : Fin n), p i ≤ x i + y i) → (∀ (i : Fin n), y i ≤ k i "
        "+ z i) → joint ≤ 2306 / 10 ^ 9 + 200 / 199 * (1 / 65536 + mean w x + mean w k + mean "
        "w z)"
    ),
    "RotationScale.sufficient": (
        "∀ (joint x k z : ℚ), joint ≤ 2306 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + k + z) → 10 "
        "^ 9 * k ≤ 742297 → 10 ^ 9 * (x + z) ≤ 3220149 → joint ≤ 1 / 250"
    ),
    "RotationScale.zero_fee": (
        "∀ (r : ℚ), 10 ^ 6 * r ≤ 88565 → 839 / 1000 * (19190611 / 32000000 + r - 3 / 5) / (161 "
        "/ 1000) ≤ 23 / 50"
    ),
    "SignedEnvelope.extract": (
        "∀ (n d e r : ℚ), 4 * 728 ≤ d + 11 / 30 * e → 76 / 10 * e ≤ 50 / 1000 * r → r ≤ 18 * "
        "(3322 + 1024 * 8) → n ≤ d + e → 12536 + 132 / 86 * n ≤ 76 / 10 * d"
    ),
    "WeightedDeletion.extract": (
        "∀ (n d e r : ℚ), 4 * 734 ≤ d + 11 / 30 * e → 101 / 10 * e ≤ 65 / 1000 * r → r ≤ 18 * "
        "(3322 + 1024 * 20) → n ≤ d + e → 12255 + 132 / 86 * n ≤ 101 / 10 * d"
    ),
    "WeightedDeletion.anchor": (
        "∀ (a b : ℕ), a ≤ 75 → b ≤ 670 → 42 * a + 43 * b ≤ 43 * 42 * 18"
    ),
    "WindowChains.align": (
        "∀ (x y : ℕ → ℤ), StrictMono x → StrictMono y → ∀ (p q : ℕ × ℕ), min p.1 p.2 = min q.1 "
        "q.2 → x p.1 - y p.2 = x q.1 - y q.2 → p = q"
    ),
    "WindowChains.count": (
        "∀ (x y : ℕ → ℤ), StrictMono x → StrictMono y → ∀ (m n w : ℕ) (s : Finset (ℕ × ℕ)), (∀ "
        "p ∈ s, p.1 < m ∧ p.2 < n) → (∀ p ∈ s, 0 ≤ x p.1 - y p.2 ∧ x p.1 - y p.2 < ↑w) → "
        "s.card ≤ WindowChains.length m n w"
    ),
    "WindowChains.projected": (
        "∀ (J dropped δ z a : ℕ) (lost rank : Fin 8 → ℕ), dropped ≤ J → J ≤ 64 → 8 * z ≤ 2048 "
        "* (64 - dropped) + 1024 * δ → ∑ i, lost i ≤ z + 8 * (64 - dropped) → (∀ (i : Fin 8), "
        "256 * (J - dropped) ≤ rank i + lost i + a) → 8 * (256 * J) ≤ ∑ i, rank i + 8 * (2112 "
        "+ 16 * δ + a + 224 * dropped)"
    ),
    "WindowChains.projectedHalf": (
        "∀ (J dropped δ z a : ℕ) (lost rank : Fin 8 → ℕ), dropped ≤ J → J ≤ 64 → 8 * z ≤ 2048 "
        "* (64 - dropped) + 1024 * δ → 2 * ∑ i, lost i ≤ z → (∀ (i : Fin 8), 128 * (J - "
        "dropped) ≤ rank i + lost i + a) → 8 * (128 * J) ≤ ∑ i, rank i + 8 * (1024 + 8 * δ + a "
        "+ 112 * dropped)"
    ),
    "WindowChains.weighted": (
        "∀ (n : ℕ) (a b drops : ℕ → ℕ), (∀ i < n, ∑ j ∈ Finset.range (i + 1), b j ≤ ∑ j ∈ "
        "Finset.range (i + 1), a j) → (∑ j ∈ Finset.range n, b j * ∑ i ∈ Finset.range n, if j "
        "≤ i then drops i else 0) ≤ ∑ j ∈ Finset.range n, a j * ∑ i ∈ Finset.range n, if j ≤ i "
        "then drops i else 0"
    ),
    "WindowChains.critical": (
        "∀ (d r : ℕ), d ≤ 4 * (192 * WindowChains.length 13 8 11 + 32 * WindowChains.length 14 "
        "8 11) → 224 * (44 * 2944) + 32 * d ≤ 224 * (r + d + 32 * 632 + 20 * 2047 + 32 * 96) → "
        "4299 ≤ r ∧ 352 * 85 ≤ 7 * r"
    ),
    "WindowChains.four": (
        "∀ (joint x y : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * x "
        "≤ 1060207 → 10 ^ 9 * y ≤ 2611042 → 10 ^ 9 * joint ≤ 3705034"
    ),
    "ChunkOrbit.injective": (
        "∀ {F : Type} [Field F] (v : ℕ → F) (θ : F), 1 + θ ^ 2048 ≠ 0 → (∀ (i : ℕ), v "
        "(i + 2048) = -v i) → (∀ (i : ℕ), ∑ j ∈ Finset.range 256, θ ^ j * v (i + j) = 0) → ∀ "
        "(i : ℕ), v i = 0"
    ),
    "ChunkOrbit.rank": (
        "∀ {F V W B : Type} [Field F] [AddCommGroup V] [_root_.Module "
        "F V] [FiniteDimensional F V] [AddCommGroup W] [_root_.Module F W] "
        "[FiniteDimensional F W] [AddCommGroup B] [_root_.Module F B] "
        "[FiniteDimensional F B] (obs : V →ₗ[F] W) (orbit : V →ₗ[F] Fin 256 → B), "
        "Function.Injective ⇑orbit → ∀ (D : Submodule F B), (∀ (v : V), obs v = 0 → ∀ (j : Fin "
        "256), orbit v j ∈ D) → Module.finrank F V ≤ Module.finrank F W + 256 * Module.finrank "
        "F ↥D"
    ),
    "ChunkOrbit.extract": (
        "∀ (n r : ℕ), 2960 ≤ n → r ≤ 151956 → 1000 * 11878 + 2750 * n + 65 * r ≤ 10100 * n"
    ),
    "ChunkOrbit.budget": (
        "∀ (joint x y : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * x "
        "≤ 1060207 → 10 ^ 9 * y ≤ 2792692 → 10 ^ 9 * joint ≤ 3887597"
    ),
    "MissingRows.eleven": (
        "∀ {X : Type} [Fintype X] (s : Equiv.Perm X) (hits wraps changes : Finset X), "
        "Fintype.card X = 4294967197 → (∀ x ∈ hits, s x ∈ hits → x ∉ wraps → x ∈ changes) → "
        "wraps.card ≤ 536870901 → changes.card ≤ 4 * 100842000 → 10 ^ 6 * hits.card ≤ 609459 * "
        "Fintype.card X"
    ),
    "MissingRows.choose": (
        "∀ (e : Fin 8 → ℕ) (z t : ℕ), 2 * ∑ i, e i ≤ z → z < 16 * (t + 1) → ∃ i, e i ≤ t"
    ),
    "MissingRows.split": (
        "∀ (z : Fin 10 → ℕ) (t : ℕ) (bad : Finset (Fin 10)), ∑ i, z i ≤ 32768 → (∀ i ∈ bad, 16 "
        "* (t + 1) ≤ z i) → bad.card * (16 * (t + 1)) ≤ 32768"
    ),
    "MissingRows.erasures": (
        "∀ (n r : ℕ), 2960 ≤ n → r ≤ 115092 → 1000 * 13535 + 3000 * n + 65 * r ≤ 10100 * n"
    ),
    "MissingRows.budget": (
        "∀ (joint x y : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * x "
        "≤ 1060207 → 10 ^ 9 * y ≤ 2682259 → 10 ^ 9 * joint ≤ 3776609"
    ),
    "AdaptiveCount.branches": (
        "∀ (z T : ℚ), 0 ≤ z → 1 ≤ T → 3 * (z * T + 1) ≤ (1 + 2 * z) * T → ∀ (W : ℕ → ℕ → ℚ), "
        "(∀ (d : ℕ), W 0 d ≤ 1) → (∀ (n : ℕ), W (n + 1) 0 ≤ (1 + 2 * z) * W n 0) → (∀ (n d : "
        "ℕ), W (n + 1) (d + 1) ≤ max ((1 + 2 * z) * W n (d + 1)) (3 * (z * W n (d + 1) + W n "
        "d))) → ∀ (n d : ℕ), W n d ≤ T ^ d * (1 + 2 * z) ^ n"
    ),
    "AdaptiveCount.seed": (
        "∀ (W : ℕ → ℕ → ℚ), (∀ (d : ℕ), W 0 d ≤ 1) → (∀ (n : ℕ), W (n + 1) 0 ≤ (1 + 2 * (9 / "
        "100)) * W n 0) → (∀ (n d : ℕ), W (n + 1) (d + 1) ≤ max ((1 + 2 * (9 / 100)) * W n (d "
        "+ 1)) (3 * (9 / 100 * W n (d + 1) + W n d))) → W 4816 251 ≤ (300 / 91) ^ 251 * (1 + 2 "
        "* (9 / 100)) ^ 4816"
    ),
    "AdaptiveCount.erasures": (
        "∀ (n r : ℕ), 2960 ≤ n → r ≤ 66440 → 1000 * 14003 + 3000 * n + 61 * r ≤ 9100 * n"
    ),
    "AdaptiveCount.pair": (
        "∀ (a b : ℕ), a ≤ 26 → b + (a - 14) < 40 → 199 ≤ 126 - max a 14 + (126 - max b 14)"
    ),
    "PointBox.fourth": (
        "∀ {M Y : Type} [Fintype M] [Fintype Y] (p : M → ℝ) (q : Y → ℝ), (∀ (i "
        ": M), 0 ≤ p i) → ∑ i, p i = 1 → (∀ (i : Y), 0 ≤ q i) → ∑ i, q i = 1 → ∀ (a : M → ℂ) "
        "(d : Y → ℂ) (c : M → Y → ℂ), (∀ (i : M), PrefixPhase.power (a i) = 1) → (∀ (i : Y), "
        "PrefixPhase.power (d i) = 1) → PrefixPhase.power (PrefixPhase.avg p fun i => a i * "
        "PrefixPhase.avg q fun j => d j * c i j) ^ 2 ≤ ∑ y, q y * ∑ z, q z * PrefixPhase.power "
        "(PrefixPhase.avg p fun i => c i y * (starRingEnd ℂ) (c i z))"
    ),
    "PointBox.budget": (
        "∀ (joint x k extra : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + (k + "
        "extra)) → 10 ^ 9 * x ≤ 1060207 → 10 ^ 9 * k ≤ 2281616 → 10 ^ 9 * extra ≤ 12420 → 10 ^ "
        "9 * joint ≤ 3386435"
    ),
    "BundleChoice.quota": (
        "∀ {I : Type} [DecidableEq I] (R : Finset I → ℤ) (S : Finset I) (k : ℤ), (∀ T ⊆ "
        "S, k * ↑T.card - R T ≤ k * ↑S.card - R S) → ∀ J ⊆ S, R S - R (S \\ J) ≤ k * ↑J.card"
    ),
    "BundleChoice.bands": (
        "∀ {I B : Type} [DecidableEq B] (b : I → B) (R D : Finset I → ℤ) (S T : Finset "
        "I) (k h : ℤ), 0 ≤ h → T ⊆ S → D S ≤ R S + 2 * h → R T ≤ D T → k * ↑T.card - R T - (2 "
        "* h + 1) * ↑(Finset.image b T).card ≤ k * ↑S.card - R S - (2 * h + 1) * "
        "↑(Finset.image b S).card → k * ↑S.card - D S ≤ k * ↑T.card - D T → Finset.image b T = "
        "Finset.image b S"
    ),
    "BundleChoice.room": (
        "∀ (m c a : ℕ), 192 ≤ m → c ≤ 23038 → a ≤ 3 → 2 * c + (2 * 764 + 1) * a + 25 ≤ 264 * m"
    ),
    "BundleChoice.remaining": (
        "∀ (joint x k z : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + k + z) → 10 ^ "
        "9 * x ≤ 1060207 → 10 ^ 9 * k ≤ 1848870 → 10 ^ 9 * z ≤ 1055663 → joint ≤ 1 / 250"
    ),
    "BundleChoice.near": (
        "∀ (joint x k z : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + k + z) → 10 ^ "
        "9 * x ≤ 1060207 → 10 ^ 9 * k ≤ 2873958 → z ≤ 0 → 10 ^ 9 * joint ≤ 3969272"
    ),
    "DigitShear.difference": (
        "∀ {U H : Type} [Fintype U] [Fintype H] [AddGroup H] (w : U → "
        "ℝ) (p : H → ℝ) (s : H → Equiv.Perm U), (∀ (i : H) (u : U), w ((s i) u) = w u) → (∀ (u "
        ": U), 0 ≤ w u) → ∑ u, w u = 1 → ∑ i, p i = 1 → (∀ (i j : H), p i = p j) → (∀ (i j : "
        "H) (u : U), (s (i - j)) ((s j) u) = (s i) u) → ∀ (f : U → ℂ), PrefixPhase.power "
        "(PrefixPhase.avg w f) ≤ ∑ i, p i * ∑ u, w u * PrefixPhase.paired (f ((s i) u)) (f u)"
    ),
    "ResidueRank.paired": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F "
        "V] [FiniteDimensional F V] (G H : Submodule F V) (s : V ≃ₗ[F] V), Disjoint G "
        "(Submodule.map s.toLinearMap G) → 2 * Module.finrank F ↥(G ⊓ H) ≤ Module.finrank F ↥(H ⊔ "
        "Submodule.map s.toLinearMap H)"
    ),
    "ResidueRank.combine": (
        "∀ {F V : Type} [Field F] [AddCommGroup V] [_root_.Module F "
        "V] [FiniteDimensional F V] {k : ℕ} (E : Fin 8 → Submodule F V) (Z : Submodule F V) (f "
        ": (Fin k → (i : Fin 8) → ↥(E i)) →ₗ[F] V), f.range ≤ Z → k * ∑ i, Module.finrank F "
        "↥(E i) ≤ Module.finrank F ↥Z + Module.finrank F ↥f.ker"
    ),
    "ResidueRank.two": (
        "∀ (e : Fin 8 → ℕ) (z δ : ℕ), 8 * z ≤ 131072 + 1024 * δ → ∑ i, e i ≤ z + 512 → ∃ i, e "
        "i ≤ 2112 + 16 * δ"
    ),
    "ResidueRank.one": (
        "∀ (e : Fin 8 → ℕ) (z δ : ℕ), 8 * z ≤ 131072 + 1024 * δ → 2 * ∑ i, e i ≤ z → ∃ i, e i "
        "≤ 1024 + 8 * δ"
    ),
    "TiltPivots.absorb": (
        "∀ {A K T : Type} [Fintype A] [DecidableEq A] [Fintype K] "
        "[Fintype T] [Add A] {w : ℝ} {p : K → A → ℂ}, TiltPivots.full w p → "
        "(∀ (i : K) (x y : A), p i (x + y) = p i x * p i y) → ∀ (g h : A → ℂ), ∑ x, w * ‖g x‖ "
        "^ 2 ≤ 1 → ∑ x, w * ‖h x‖ ^ 2 ≤ 1 → ∀ (b : T → A) (u : T → ℂ) (d : ℝ), 0 ≤ d → (∀ (i : "
        "K), ‖∑ t, u t * (starRingEnd ℂ) (p i (b t))‖ ≤ d) → ‖∑ t, u t * ∑ x, ↑w * g x * h (x "
        "+ b t)‖ ≤ d"
    ),
    "LowParity.cases_checked": (
        "∀ (x y z : Fin 3) (a b c d : Fin 2), LowParity.valid (↑x + 1) (↑y + 1) (↑z + 1) ↑a ↑b "
        "↑c ↑d"
    ),
    "LowParity.witness": ("LowParity.signs 1 1 2 0 = 6"),
    "LowParity.mixed": (
        "∀ (s x y z : ℚ), 93 / 16 - (3 / 2 * x + y + z) ≤ s → x ≤ 246 / 1000 * (31 / 16) → y ≤ "
        "246 / 1000 * (31 / 16) → z ≤ 246 / 1000 * (31 / 16) → 3834 / 1000 ≤ s"
    ),
    "LowParity.selected": (
        "∀ {n : ℕ} (w : Raw n) (energy first quotient : Fin n → ℚ) (actual : ℚ), (1 - 525779 / "
        "10 ^ 9) * mean w first ≤ LowCover.firstError → (1 - 525779 / 10 ^ 9) * mean w "
        "quotient ≤ LowCover.quotientError → (∀ (i : Fin n), energy i ≤ 1024 * 14336 - 7133696 "
        "+ 7133696 * first i + 191856 * quotient i) → (1 - 17272 / 10 ^ 14) * actual ≤ mean w "
        "energy → actual ≤ 7546757"
    ),
    "PackedLanes.lane": (
        "∀ {n : ℕ} (w : Raw n) (benefit count absent missing : Fin n → ℚ), (∀ (i : Fin n), "
        "3196 * (1 + -1 * absent i) + 413 * count i ≤ benefit i) → 2 * mean w absent ≤ 235 / "
        "1000 + mean w missing → mean w missing ≤ 102 / 1000 → 3834 / 1000 ≤ mean w count → "
        "4236 ≤ mean w benefit"
    ),
    "PackedLanes.group": (
        "∀ {n : ℕ} (w : Raw n) (energy : Fin n → ℚ) (a : Fin 8 → Fin n → ℚ) (b : Fin 4 → Fin n "
        "→ ℚ), (∀ (i : Fin n), 2 * ∑ j, a j i + ∑ j, b j i ≤ 20 * (16 * 14336) + -20 * energy "
        "i) → (∀ (j : Fin 8), 16 * 4236 ≤ mean w (a j)) → (∀ (j : Fin 4), 16 * 4236 ≤ mean w "
        "(b j)) → mean w energy ≤ 161600"
    ),
    "SparseMaximum.average": (
        "∀ {n : ℕ} (w : Raw n) (l r m g z : Fin n → ℚ) (fee : ℚ), (∀ (i : Fin n), m i ≤ 28672) "
        "→ (∀ (i : Fin n), (if 16971 < l i + r i + m i then 1 else 0) ≤ g i + z i) → (mean w "
        "fun i => max (l i - 6016) 0) ≤ 4 → (mean w fun i => max (r i - 6016) 0) ≤ 4 → mean w "
        "z ≤ 3899691 / 10 ^ 9 + fee → (mean w fun i => l i + r i + m i) ≤ 16979 + 23733 * "
        "(mean w g + fee + 3899691 / 10 ^ 9)"
    ),
    "VaryingDigit.consistency": (
        "∀ {n : ℕ} (w : Raw n) (hard gain : Fin n → ℚ), (∀ (i : Fin n), 6990 * (80 - hard i) ≤ "
        "80 * gain i) → mean w hard ≤ 10844 / 1000 → 6042 ≤ mean w gain"
    ),
    "BridgePrice.support": (
        "∀ {n : ℕ} (w v e f : Fin n → ℚ) (l m a u b r c p z : ℚ), 0 ≤ m → m ≤ 44 → ∑ i, w i ≤ "
        "1 → u * (l + m * a) ≤ u * p → c ≤ ∑ i, (v i + e i) → (∀ (i : Fin n), 0 ≤ e i) → (∀ (i "
        ": Fin n), w i * (u * (l + m * a)) + m * v i ≤ f i) → (1 - u) * l + m * (b + r - u * "
        "a) ≤ z → l + m * (b + c + r) ≤ u * p * (1 - ∑ i, w i) + ∑ i, (f i + 44 * e i) + z"
    ),
    "BridgePrice.combine": (
        "∀ {n : ℕ} (w : Raw n) (p x y k z : Fin n → ℚ), ∀ joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 "
        "/ 65536 + mean w p), (∀ (i : Fin n), p i ≤ x i + y i) → (∀ (i : Fin n), y i ≤ k i + z "
        "i) → joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + mean w x + mean w k + mean w z)"
    ),
    "BridgePrice.sufficient": (
        "∀ (joint x k z : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + k + z) → 10 ^ "
        "9 * k ≤ 841939 → 10 ^ 9 * (x + z) ≤ 3122801 → joint ≤ 1 / 250"
    ),
    "BridgePrice.cutoff": (
        "∀ (joint x k z : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + k + z) → 10 ^ "
        "9 * k ≤ 2480094 → 10 ^ 9 * x ≤ 1463949 → z ≤ 0 → 10 ^ 9 * joint ≤ 3979199"
    ),
    "CoveredTail.cover": (
        "∀ {I : Type} [Fintype I] (w v a : I → ℚ) (x t s e : ℚ), (∀ (i : I), 0 ≤ w i) → ∑ i, w "
        "i ≤ 1 → 0 ≤ s → (∀ (i : I), max (v i - s) 0 ≤ a i) → x ≤ ∑ i, w i * v i + e → t ≤ x → "
        "t - s - e ≤ ∑ i, w i * a i"
    ),
    "GridSupport.combine": (
        "∀ {I : Type} [Fintype I] (w v a : I → ℚ), (∀ (i : I), 0 ≤ w i) → ∑ i, w i = 1 → (∀ (i "
        ": I), GridSupport.Offers (v i) (a i)) → GridSupport.Offers (∑ i, w i * v i) (∑ i, w i "
        "* a i)"
    ),
    "HingeCharge.clipped": (
        "∀ (x r t b c u : ℚ), 0 < c → c * (1 - t) = 1 → r ≤ b → 0 ≤ u → min 1 (multiplier (x + "
        "r) * u) ≤ c * u + c * max (x - (t - b)) 0"
    ),
    "MaskClasses.two_classes": (
        "∀ {F I E Z M N : Type} [Field F] [Fintype I] [AddCommGroup E] [_root_.Module F E] "
        "[FiniteDimensional F E] [Fintype Z] [Fintype M] [Fintype N] [DecidableEq (I → F)] (A "
        ": I → Finset F), (∀ (i : I), (A i).card ≤ 8) → ∀ (x : Z → I → F), (∀ (z : Z) (i : I), "
        "x z i ∈ A i) → ∀ (C : ℕ), (∀ (u : I → F), (Finset.univ.filter fun z => x z = u).card "
        "≤ C) → ∀ (hit : Finset (Z × M × N)) (y : Z → M × N → E) (decode : M × N → M × N → E × "
        "E →ₗ[F] I → F), (∀ (z : Z) (m n : M × N), m.1 ≠ n.1 → m.2 ≠ n.2 → (z, m) ∈ hit → (z, "
        "n.1, m.2) ∈ hit → (z, m.1, n.2) ∈ hit → (decode m n) (y z m - y z (n.1, m.2), y z m - "
        "y z (m.1, n.2)) = x z) → hit.card ≤ Fintype.card Z * (Fintype.card M + Fintype.card "
        "N) + Fintype.card (M × N) ^ 2 * (C * 8 ^ (2 * Module.finrank F E))"
    ),
    "MaskDifference.two_hits": (
        "∀ {F I E Z M : Type} [Field F] [Fintype I] [AddCommGroup E] [_root_.Module F E] "
        "[FiniteDimensional F E] [Fintype Z] [Fintype M] [DecidableEq (I → F)] (A : I → Finset "
        "F), (∀ (i : I), (A i).card ≤ 8) → ∀ (x : Z → I → F), (∀ (z : Z) (i : I), x z i ∈ A i) "
        "→ ∀ (C : ℕ), (∀ (u : I → F), (Finset.univ.filter fun z => x z = u).card ≤ C) → ∀ (hit "
        ": Finset (Z × M)) (y : Z → M → E) (W : Submodule F E), (∀ (z : Z) (m : M), (z, m) ∈ "
        "hit → y z m ∈ W) → ∀ (decode : M → M → E →ₗ[F] I → F), (∀ (z : Z) (m n : M), m ≠ n → "
        "(z, m) ∈ hit → (z, n) ∈ hit → (decode m n) (y z m - y z n) = x z) → hit.card ≤ "
        "Fintype.card Z + Fintype.card M ^ 2 * (C * 8 ^ Module.finrank F ↥W)"
    ),
    "ResidualCubic.cubic": (
        "∀ (v e : ℚ), -9 / 8 ≤ v → 0 ≤ e → GridSupport.Offers v (ResidualCubic.old v e) → "
        "GridSupport.Offers v (ResidualCubic.revised v e)"
    ),
    "ShiftedReserve.average": (
        "∀ {I : Type} [Fintype I] (u s a : I → ℚ), (∀ (i : I), 0 < s i) → (∀ (i : I), u i ^ 2 "
        "≤ s i * a i) → 0 < ∑ i, s i → (∑ i, u i) ^ 2 ≤ (∑ i, s i) * ∑ i, a i"
    ),
    "TiltedResidual.comparison": (
        "∀ (l t u v e : ℚ), u * ((1 + l) * (1 + t) ^ 2) = 4 / 3 → 0 ≤ u → l ≤ 9 / 8 → -l ≤ v → "
        "0 ≤ e → TiltedResidual.linear l t ≤ 1 / 2 → 0 ≤ TiltedResidual.tilt l t (1 / 4) → "
        "GridSupport.Offers v (ResidualCubic.old v e) → GridSupport.Offers v "
        "(TiltedResidual.amount l t u v e)"
    ),
    "MarginalCost.restore": (
        "∀ {k n : ℕ} (w : Raw n) (f : Fin k → Fin n → ℚ) (y : Fin n → ℚ), (∀ (j : Fin k) (i : "
        "Fin n), f j i ≤ 1) → (∀ (i : Fin n), y i ≤ 1) → (mean w fun i => "
        "MarginalRepair.retain f i * y i) + 1 / 2 ^ 48 ≤ 1511781 / 10 ^ 9 → (∑ j, mean w fun i "
        "=> 1 - f j i) ≤ 1 / 2 ^ 59 → 10 ^ 9 * mean w y ≤ 1511781"
    ),
    "MarginalCost.combine": (
        "∀ {n : ℕ} (w : Raw n) (p x y : Fin n → ℚ), ∀ joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / "
        "65536 + mean w p), (∀ (i : Fin n), p i ≤ x i + y i) → 10 ^ 9 * mean w x ≤ 1463949 → "
        "10 ^ 9 * mean w y ≤ 1511781 → 10 ^ 9 * joint ≤ 3006020"
    ),
    "MarginalCost.small": (
        "∀ {n : ℕ} (w : Raw n) (p x y : Fin n → ℚ), ∀ joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / "
        "65536 + mean w p), (∀ (i : Fin n), p i ≤ x i + y i) → 10 ^ 9 * mean w x ≤ 1060207 → "
        "10 ^ 9 * mean w y ≤ 1511781 → 10 ^ 9 * joint ≤ 2600250"
    ),
    "MarginalRepair.marginal": (
        "∀ {n k : ℕ} (w : Raw n) (f : Fin k → Fin n → ℚ) (x : Fin n → ℚ), (∀ (j : Fin k) (i : "
        "Fin n), 0 ≤ f j i) → (∀ (j : Fin k) (i : Fin n), f j i ≤ 1) → ∀ (j : Fin k), (∀ (i : "
        "Fin n), 0 ≤ x i) → (mean w fun i => MarginalRepair.retain f i * x i) ≤ mean w fun i "
        "=> f j i * x i"
    ),
    "MarginalRepair.recover": (
        "∀ {n k : ℕ} (w : Raw n) (f : Fin k → Fin n → ℚ) (y : Fin n → ℚ), (∀ (j : Fin k) (i : "
        "Fin n), f j i ≤ 1) → (∀ (i : Fin n), y i ≤ 1) → mean w y ≤ (mean w fun i => "
        "MarginalRepair.retain f i * y i) + ∑ j, mean w fun i => 1 - f j i"
    ),
    "MarginalRepair.repair": (
        "∀ {U T H B : Type*} [AddCommGroup U] "
        "[AddCommGroup T] [AddCommGroup H] [AddCommGroup B] (t : U "
        "→+ T) (h : U →+ H) (b : U →+ B), (∀ (z : H), ∃ u, t u = 0 ∧ h u = z) → (∀ (y : B), ∃ "
        "u, t u = 0 ∧ h u = 0 ∧ b u = y) → ∀ (z : H), ∃ u, t u = 0 ∧ h u = z ∧ b u = 0"
    ),
    "HighPairAssembly.combine": (
        "∀ {n : ℕ} (w : Raw n) (X Y : Fin n → ℚ) {a b t u : ℚ}, 0 < a → 0 < b → (mean w fun i "
        "=> max (X i - t) 0 ^ 4) ≤ a ^ 4 → (mean w fun i => max (Y i - u) 0 ^ 4) ≤ b ^ 4 → "
        "(mean w fun i => max (X i + Y i - (t + u)) 0 ^ 4) ≤ (a + b) ^ 4"
    ),
    "HighPairAssembly.layouts": (
        "∀ (moment : ℚ), 512 * 10 ^ 4 * moment ≤ 64 * 3367 ^ 4 + 240 * 3426 ^ 4 + 24 * 3717 ^ "
        "4 + 88 * 3403 ^ 4 + 16 * 3483 ^ 4 + 16 * 3334 ^ 4 + 64 * 3252 ^ 4 → moment ≤ 341 ^ 4"
    ),
    "HighPairFourth.shifted": (
        "∀ {n : ℕ} (w : Raw n) (H d x : Fin n → ℚ) (c k b a : ℚ), 0 < k → 0 < b → (∀ (i : Fin "
        "n), H i ≤ c + d i + x i) → (mean w fun i => d i ^ 3 * x i) = 0 → (mean w fun i => x i "
        "^ 4) ≤ k ^ 4 → (mean w fun i => (d i * x i) ^ 2) ≤ b ^ 2 → (mean w fun i => d i ^ 4) "
        "≤ a ^ 4 → (mean w fun i => max (H i - c) 0 ^ 4) ≤ k ^ 4 + 4 * k ^ 2 * b + 6 * b ^ 2 + "
        "a ^ 4"
    ),
    "RetryMixture.interval": (
        "∀ {m : ℕ} (a x z : Fin m → ℚ) (p u base remainder : ℚ), p ≤ u → (∀ (j : Fin m), 0 ≤ a "
        "j) → (∀ (j : Fin m), x j ≤ z j) → u - base - RetryMixture.fee a x ≤ remainder → p ≤ "
        "base + RetryMixture.fee a z + remainder"
    ),
    "RetryMixture.mix": (
        "∀ {n m : ℕ} (w : Raw n) (a : Fin m → ℚ) (x : Fin n → Fin m → ℚ), (mean w fun i => "
        "RetryMixture.fee a (x i)) = RetryMixture.fee a fun j => mean w fun i => x i j"
    ),
    "RetryMixture.charge": (
        "∀ {n m : ℕ} (w : Raw n) (a : Fin m → ℚ) (x : Fin n → Fin m → ℚ) (p r : Fin n → ℚ) "
        "(base : ℚ), (∀ (j : Fin m), 0 ≤ a j) → (∀ (j : Fin m), (mean w fun i => x i j) ≤ 1) → "
        "(∀ (i : Fin n), p i ≤ base + RetryMixture.fee a (x i) + r i) → mean w p ≤ base + ∑ j, "
        "a j + mean w r"
    ),
    "RetryMixture.first": (
        "∀ (p joint : ℚ), p ≤ 1 / 2 ^ 24 + 60561199 / 10 ^ 12 → joint ≤ 205 / 10 ^ 12 + "
        "1000421 / 995000 * p → 10 ^ 9 * joint ≤ 60952"
    ),
    "RetryMixture.larger": (
        "∀ (p joint : ℚ), p ≤ 1 / 2 ^ 24 + 1999511431 / 10 ^ 12 → joint ≤ 205 / 10 ^ 12 + "
        "1000421 / 995000 * p → 10 ^ 9 * joint ≤ 2010466"
    ),
    "RetryMixture.target": (
        "∀ (p residual joint : ℚ), p ≤ 1 / 2 ^ 24 + 1999511431 / 10 ^ 12 + residual → 10 ^ 9 * "
        "residual ≤ 1978753 → joint ≤ 205 / 10 ^ 12 + 1000421 / 995000 * p → joint ≤ 1 / 250"
    ),
    "SeparateRetry.chord": (
        "∀ (t a b c d k : ℚ), 0 ≤ t → t ≤ 1 → a ≤ b → d ≤ c → k ≤ a * c → k ≤ b * d → k ≤ ((1 "
        "- t) * a + t * b) * ((1 - t) * c + t * d)"
    ),
    "SeparateRetry.divide": (
        "∀ (p x g c d k : ℚ), p ≤ 1 → 0 ≤ x → 0 ≤ c → 0 < d → k ≤ g * d → p * (d - c) ≤ k * x "
        "→ p ≤ x * g + c / d"
    ),
    "SeparateRetry.split": (
        "∀ {n : ℕ} (w u price : Fin n → ℚ) (x g : ℚ), x = ∑ i, u i → (∀ (i : Fin n), 0 ≤ u i) "
        "→ (∀ (i : Fin n), u i ≤ w i) → x * g ≤ ∑ i, u i * price i + ∑ i, w i * max (g - price "
        "i) 0"
    ),
    "SeparateRetry.clip": (
        "∀ (p a b : ℚ), p ≤ 1 → 0 ≤ a → 0 ≤ b → p ≤ a + b → p ≤ min 1 a + min 1 b"
    ),
    "SeparateRetry.combine": (
        "∀ {n : ℕ} (w : Raw n) (p x y : Fin n → ℚ), ∀ joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / "
        "65536 + mean w p), (∀ (i : Fin n), p i ≤ x i + y i) → joint ≤ 1 / 10 ^ 9 + 200 / 199 "
        "* (1 / 65536 + mean w x + mean w y)"
    ),
    "SeparateRetry.sufficient": (
        "∀ (joint x y : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * (x "
        "+ y) ≤ 3964740 → joint ≤ 1 / 250"
    ),
    "SeparateRetry.image": (
        "∀ (joint x y : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * x "
        "≤ 1562236 → 10 ^ 9 * y ≤ 2402504 → joint ≤ 1 / 250"
    ),
    "SeparateRetry.reference": (
        "∀ (joint x y : ℚ), joint ≤ 1 / 10 ^ 9 + 200 / 199 * (1 / 65536 + x + y) → 10 ^ 9 * x "
        "≤ 1562236 → 10 ^ 9 * y ≤ 1526961 → 10 ^ 9 * joint ≤ 3120058"
    ),
    "CappedRetry.mask": (
        "∀ {n : ℕ} (w : Raw n) (d H z : Fin n → ℚ), ∀ p ≤ 1, (∀ (j : Fin n), 0 ≤ z j) → (∀ (j "
        ": Fin n), H j ≤ 966 + z j) → p ≤ 1 / 65536 + (mean w fun j => max (d j + H j - 3000) "
        "0 ^ 4) / 5362 ^ 4 → p ≤ 1 / 65536 + CappedRetry.offer w d + CappedRetry.highRate * "
        "mean w fun j => z j ^ 4"
    ),
    "CappedRetry.charge": (
        "∀ {n m : ℕ} (w : Raw m) (law : Fin m → Raw n) (d z : Fin m → Fin n → ℚ) (p : Fin m → "
        "ℚ), ∀ joint ≤ 205 / 10 ^ 12 + 1000421 / 995000 * mean w p, (∀ (a : Fin m), p a ≤ 1 / "
        "65536 + CappedRetry.offer (law a) (d a) + CappedRetry.highRate * mean (law a) fun j "
        "=> z a j ^ 4) → (mean w fun a => mean (law a) fun j => z a j ^ 4) ≤ 713 ^ 4 → joint ≤ "
        "205 / 10 ^ 12 + 1000421 / 995000 * ((1 / 65536 + mean w fun a => CappedRetry.offer "
        "(law a) (d a)) + 1345 ^ 3 * 713 / 5362 ^ 4)"
    ),
    "CappedRetry.threshold": (
        "∀ (joint raw : ℚ), joint ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 65536 + raw + 1345 "
        "^ 3 * 713 / 5362 ^ 4) → 10 ^ 9 * raw ≤ 1864372 → joint ≤ 1 / 250"
    ),
    "CappedRetry.subevent": (
        "∀ (joint : ℚ), joint ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 65536 + 1 / 500) → 10 ^ 9 * joint ≤ "
        "2026239"
    ),
    "CappedRetry.remainder": (
        "∀ (joint raw : ℚ), joint ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 65536 + 1 / 500 + "
        "raw) → 10 ^ 9 * raw ≤ 1963066 → joint ≤ 1 / 250"
    ),
    "JointRetry.fourth_column": (
        "∀ {n : ℕ} (w : Raw n) (d H x : Fin n → ℚ), (∀ (j : Fin n), 0 ≤ x j) → (∀ (j : Fin n), "
        "H j ≤ 966 + x j) → (mean w fun j => x j ^ 4) ≤ 713 ^ 4 → (mean w fun j => max (d j - "
        "2034) 0 ^ 4) ≤ 492 ^ 4 → (mean w fun j => max (d j + H j - 3000) 0 ^ 4) ≤ 1205 ^ 4"
    ),
    "JointRetry.sufficient": (
        "∀ (joint moment : ℚ), joint ≤ 205 / 10 ^ 12 + 1000421 / 995000 * (1 / 65536 + moment "
        "/ 4804 ^ 4) → moment ≤ 1205 ^ 4 → joint ≤ 1 / 250"
    ),
    "JointRetry.grid_hinge": (
        "∀ {n m : ℕ} (w : Raw n) (v : Raw m) (z : Fin m → ℤ) (guide : Fin n → ℚ) (N c ρ err "
        "gap p : ℚ), 0 < N → 0 ≤ ρ → (mean w fun i => max (guide i - (c - N)) 0) ≤ (ρ * mean v "
        "fun i => max (N + ↑(z i)) 0) + err → (ρ * mean v fun i => ((N + 1) / N) ^ z i) ≤ p → "
        "err ≤ p * gap → (mean w fun i => max (guide i - (c - N)) 0) ≤ p * (c + gap - (c - N))"
    ),
    "GridRounding.single": (
        "∀ (p h x a b c upper : ℚ), 0 ≤ p → 0 ≤ h → 0 ≤ x → x ≤ 1 → a ≤ c → 2 * b ≤ a + c → 4 "
        "/ 5 * p * h ^ 2 * upper ≤ a + c - 2 * b - p * h * (c - a) - p * h ^ 2 * (c + a) → 4 / "
        "5 * p * h ^ 2 * upper ≤ GridRounding.factor p (x - h) * a + GridRounding.factor p (x "
        "+ h) * c - 2 * GridRounding.factor p x * b"
    ),
    "GridRounding.paired": (
        "∀ (p h x y : ℚ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → -(4 * p + 3 * p ^ 2) * h ^ 2 ≤ "
        "GridRounding.factor p (x - h) * GridRounding.factor p (y + h) + GridRounding.factor p "
        "(x + h) * GridRounding.factor p (y - h) - 2 * GridRounding.factor p x * "
        "GridRounding.factor p y"
    ),
    "GridRounding.move": (
        "∀ {ι κ : Type} (s : Finset ι) (t : Finset κ) (w : ι → κ → ℚ) (g : ι → ℚ) (f : κ → ℚ), "
        "(∀ (i : ι) (j : κ), 0 ≤ w i j) → (∀ (i : ι), ∑ j ∈ t, w i j = 1) → (∀ (j : κ), ∑ i ∈ "
        "s, w i j ≤ 23 / 59) → (∀ (j : κ), 0 ≤ f j) → (∀ (i : ι) (j : κ), 0 < w i j → g i ≤ f "
        "j) → ∑ i ∈ s, g i ≤ 23 / 59 * ∑ j ∈ t, f j"
    ),
    "GridRounding.aggregate": (
        "∀ (p h z left right total : ℚ), 0 ≤ p → p ≤ 1 / 50 → 0 ≤ z → 4 / 5 * p * h ^ 2 * z ≤ "
        "23 / 59 * left → 4 / 5 * p * h ^ 2 * z ≤ 23 / 59 * right → -(4 * p + 3 * p ^ 2) * h ^ "
        "2 * z ≤ total → 0 ≤ left + right + total"
    ),
    "JointRetry.survival": (
        "∀ {n k : ℕ} (w : Raw n) (q : Fin n → ℚ) (d : ℕ), 0 < d → ∀ (r : ℚ) (b : Fin k → Fin n "
        "→ ℚ) (t c : Fin k → ℚ), (∀ (i : Fin n), 0 ≤ q i) → (∀ (i : Fin n), q i ≤ 1) → 0 ≤ r → "
        "r ^ d ≤ mean w (JointRetry.weight q d) → 0 < mean w (JointRetry.weight q d) → (∀ (i : "
        "Fin n), q i ≤ ∑ j, b j i) → (∀ (j : Fin k), (mean w fun i => max (b j i - t j) 0) ≤ "
        "mean w (JointRetry.weight q d) * (c j - t j)) → r ≤ ∑ j, c j"
    ),
    "JointRetry.integrate": (
        "∀ {n k m : ℕ} (w : Raw m) (v : Fin m → Raw n) (q : Fin m → Fin n → ℚ) (d : ℕ), 0 < d "
        "→ ∀ (b : Fin m → Fin k → Fin n → ℚ) (floor slope : ℚ) (fee : Fin m → ℚ) (bad : Fin m "
        "→ Bool), (∀ (a : Fin m) (i : Fin n), 0 ≤ q a i) → (∀ (a : Fin m) (i : Fin n), q a i ≤ "
        "1) → (∀ (a : Fin m) (i : Fin n), q a i ≤ ∑ j, b a j i) → 0 ≤ floor → 0 ≤ slope → (∀ "
        "(a : Fin m), 0 ≤ fee a) → mean w fee ≤ 1 → (∀ (a : Fin m), bad a = false → ∀ (p : ℚ), "
        "floor + slope * fee a < p → p ≤ 1 → ∃ (r : ℚ) (t c : Fin k → ℚ), 0 ≤ r ∧ r ^ d ≤ p ∧ (∀ (j : Fin k), "
        "(mean (v a) fun i => max (b a j i - t j) 0) ≤ p * (c j - t j)) ∧ ∑ j, c j < r) → "
        "(mean w fun a => mean (v a) (JointRetry.weight (q a) d)) ≤ floor + slope + Mask.tail "
        "w bad"
    ),
    "MarginalProducts.correction": (
        "∀ {m : ℕ}, m ≠ 0 → ∀ (x y b : Fin m → ℝ) (δ : ℝ), 0 ≤ δ → (∀ (i : Fin m), 0 ≤ x i) → "
        "(∀ (i : Fin m), 0 ≤ y i) → (∀ (i : Fin m), 0 < b i) → (∀ (i : Fin m), x i ^ m + δ * y "
        "i ^ m ≤ b i ^ m) → ∏ i, x i + δ * ∏ i, y i ≤ ∏ i, b i"
    ),
    "OppositePrice.price": (
        "∀ {m n : ℕ} (d : Reached m n) (s raw : ℚ), 3 ≤ s → OppositePrice.priced d s raw → 10 "
        "^ 9 * expected d ≤ 10 ^ 9 * (gamma / gap * 5 * (scale - (alpha + beta) * ((scale + "
        "62000000000) / s) + (alpha + beta) * ((5000000001 / 5000000000 * (raw + 62000000000) "
        "+ (scale + 62000000000) * (220 / 10 ^ 12)) / s)))"
    ),
    "OppositePrice.bound": (
        "∀ {m n : ℕ} (d : Reached m n), OppositePrice.priced d 5 193704689984 → 10 ^ 9 * "
        "expected d ≤ 11554208067"
    ),
    "OppositePrice.single": (
        "∀ {m n : ℕ} (d : Reached m n), OppositePrice.priced d 4 137427906602 → 10 ^ 9 * "
        "expected d ≤ 11114324728"
    ),
    "OppositePrice.selector": (
        "∀ {m n : ℕ} (d : Reached m n), OppositePrice.priced d 3 134549985452 → 10 ^ 9 * "
        "expected d ≤ 10642317323"
    ),
    "OrbitCorrections.rotate": (
        "∀ {ι Ω : Type} (s : Finset ι) (u : Finset Ω) (p : Ω → ℝ) (d : ι → ℝ) (z : ι → Ω → ℝ) "
        "(x : Ω → ℝ) (c : ℝ), (∀ (i : Ω), 0 ≤ p i) → ∑ i ∈ u, p i = 1 → (∀ (j : ι), 0 ≤ d j) → "
        "(∀ (j : ι) (i : Ω), 0 ≤ z j i ∧ z j i ≤ 1) → (∀ (i : Ω), 0 ≤ x i) → 0 ≤ c → (∀ (j : "
        "ι), ∑ i ∈ u, p i * z j i ≤ c * ∑ i ∈ u, x i) → ∑ i ∈ u, p i * ∏ j ∈ s, (1 + d j * z j "
        "i) ≤ ∏ i ∈ u, (1 + (∏ j ∈ s, (1 + d j) - 1) * c * x i)"
    ),
    "CarryBudget.affine": (
        "∀ {m n : ℕ} (d : Reached m n) (e : Fin m → ℚ) (s b : ℚ), 3 ≤ s → (∀ (j : Fin m), 0 ≤ "
        "e j) → (∀ (j : Fin m), let h := d.history j; mean h.raw (pooled h) ≤ s * V h - "
        "62000000000 + e j) → ∑ j, d.mass j * e j ≤ b → expected d ≤ gamma / gap * 5 * (scale "
        "- (alpha + beta) * ((scale + 62000000000) / s) + (alpha + beta) * (b / s))"
    ),
    "CarryBudget.uniform": (
        "∀ {m n : ℕ} (d : Reached m n) (e : Fin m → ℚ), (∀ (j : Fin m), 0 ≤ e j) → (∀ (j : Fin "
        "m), let h := d.history j; mean h.raw (pooled h) ≤ 6 * V h - 62000000000 + e j) → ∑ j, "
        "d.mass j * e j ≤ 5000000001 / 5000000000 * (196750041897 + 62000000000) + (scale + "
        "62000000000) * (220 / 10 ^ 12) → 10 ^ 9 * expected d ≤ 11717307265"
    ),
    "IntervalCollision.conditional": (
        "∀ {G Ω : Type} [Fintype G] [Fintype Ω] (weight : Ω → ℚ) (mass : G → "
        "ℚ) (e : Ω → Equiv.Perm G), (∀ (a : Ω), 0 ≤ weight a) → ∑ a, weight a * ∑ i, mass i * "
        "mass ((e a) i) ≤ (∑ a, weight a) * ∑ i, mass i ^ 2"
    ),
    "QuarterTurns.correlation": (
        "∀ {n : ℕ} {u v w z : Fin n → ℚ} {e r : ℚ}, QuarterTurns.Gram u v w z e r → 0 < e → 2 "
        "* r ^ 2 ≤ e ^ 2"
    ),
    "QuarterTurns.align": (
        "∀ (x y a b t : ℚ), x ≤ a → y ≤ a → x + y = a + b → QuarterTurns.hinge x t + "
        "QuarterTurns.hinge y t ≤ QuarterTurns.hinge a t + QuarterTurns.hinge b t"
    ),
    "SignedCarryCost.channel": (
        "∀ {n : ℕ} (w : Raw n) (z : Fin n → ℤ) (u : ℚ), ((mean w fun i => "
        "↑(SignedCarryCost.middle (z i)) ^ 2) = mean w fun i => ↑(SignedCarryCost.middle (-z "
        "i)) ^ 2) → (224 * mean w fun i => ↑(z i) ^ 2) ≤ 54408 / 1000 * u → (mean w fun i => "
        "SignedCarryCost.correction (z i)) ≤ 2427 / 8 → (224 * mean w fun i => "
        "↑(SignedCarryCost.middle (z i)) ^ 2) ≤ 6801 / 32000 * u + 16989 / 64"
    ),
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
