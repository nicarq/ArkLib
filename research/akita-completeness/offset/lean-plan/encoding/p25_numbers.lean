namespace AkitaOffset

namespace Enc

open PackedConv

/-! ## The numbers, evaluated by the kernel

`encoding/charge.py` recomputes each literal below from `budget.encoding_bound(True)`. -/

section Numbers

/-- `∑ l < n, f l` as a recursion that the kernel evaluates. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ l ∈ range n, f l := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- `lcm (1, …, 61)`, the common denominator of the hinge. -/
def lcm61 : ℕ := 591133442051411133755680800

theorem lcm61_dvd : ∀ a, a < 62 → a ≠ 0 → lcm61 % a = 0 := by decide +kernel

/-- `32 · lcm61` times the part of the hinge beyond `d_+`, at distance `a` from the pivot. -/
def extraN (a : ℕ) : ℕ := if a = 0 then 128 * lcm61 else if a < 62 then 217 * lcm61 / a else 0

/-- `32 · lcm61 · hinge (v − H)`. -/
def hingeN (v H : ℕ) : ℕ :=
  if H ≤ v then (v - H) * (32 * lcm61) + extraN (v - H) else extraN (H - v)

/-- The weight of the value `16 · (g − 1792)` of seven rows: the hinges of the 64 upper tails
(pivot `2000 − v`, slope `1/48`) and of the 64 lower tails (pivot `2000 + v`, slope `1/49`),
times `48 · 49 · 32 · lcm61`. -/
def Ftot (g : ℕ) : ℕ :=
  49 * sumTo 64 (fun v => hingeN (16 * g) (30672 - v)) +
    48 * sumTo 64 (fun v => hingeN (16 * g) (30672 + v))

/-- The magnitudes of `pack (16, …, 16)` in units of 16: 32 singles, 48 pair sums, 48 pair
differences. -/
def uvec (p : Fin 128) : ℕ :=
  if p.val < 16 then 1 else if p.val < 64 then 2 else if p.val < 80 then 1 else 0

/-- `48 · 49 · 32 · lcm61` times the sum over `R` shell rows of weight `W` at a vertex of the 128
hinges. The packed law of one row is a product of 128 cell laws in base `β₁`; its slice at `W`
hits is rewritten in base `β` and raised to the power `R`. -/
def Fsum (β₁ β L W R : ℕ) : ℕ :=
  wsum β Ftot (R * L + 1) 0
    (repack β₁ β L
      ((cellNum β₁ L 1 ^ 32 * cellNum β₁ L 2 ^ 48 * cellNum β₁ L 0 ^ 48) / β₁ ^ (W * L) % β₁ ^ L) ^ R)

def FsumVal : ℕ := 415990284164894152238642509520398366683613386228434495808004687820107776078599910692141968800682479268449552830320648801486485706557142914634464612666701433254479838888570521886949349022145574513111369195686944494420794346132928877358890072710882970778469740734084235504601613050348953185355300864

theorem Fsum_eq : Fsum (2 ^ 203) (2 ^ 1421) 513 31 7 = FsumVal := by decide +kernel

theorem three_pow_lt : 3 ^ 128 < 2 ^ 203 := by decide +kernel

theorem three_pow_seven_lt : (3 ^ 128) ^ 7 < 2 ^ 1421 := by decide +kernel

theorem uvec_le (p : Fin 128) : uvec p ≤ 2 := by
  unfold uvec
  split_ifs <;> omega

theorem uvec_image : (univ : Finset (Fin 128)).image uvec = {1, 2, 0} := by decide +kernel

theorem uvec_count :
    #{p : Fin 128 | uvec p = 1} = 32 ∧ #{p : Fin 128 | uvec p = 2} = 48 ∧
      #{p : Fin 128 | uvec p = 0} = 48 := by decide +kernel

theorem prod_uvec (F : ℕ → ℕ) : ∏ p : Fin 128, F (uvec p) = F 1 ^ 32 * F 2 ^ 48 * F 0 ^ 48 := by
  rw [prod_comp F uvec, uvec_image, prod_insert (by decide), prod_insert (by decide),
    prod_singleton, uvec_count.1, uvec_count.2.1, uvec_count.2.2]
  ring

theorem sum_vertex_of {β₁ β L : ℕ} (W R : ℕ) (hL : 4 * 128 < L) (hβ1 : 3 ^ 128 < β₁)
    (hβ : (3 ^ 128) ^ R < β) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell 128 W, Ftot (∑ r, Vn uvec (M r)) =
      Fsum β₁ β L W R := by
  rw [sum_rows_eq uvec uvec_le W R hL hβ1 hβ Ftot, prod_uvec]
  rfl

/-- **The seven-row hinge sum at a vertex**, exactly. -/
theorem sum_vertex :
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Ftot (∑ r, Vn uvec (M r)) = FsumVal :=
  (sum_vertex_of 31 7 (by norm_num) three_pow_lt three_pow_seven_lt).trans Fsum_eq

/-- The number of signed 31-subsets of 128 positions. -/
def cardShell : ℕ := 1046949673839956231392050469602223718400

theorem choose_eq : Nat.choose 128 31 * 2 ^ 31 = cardShell := by decide +kernel

/-- The first ceiling `Hc` against the exact hinge sum. -/
theorem H_nat : 128 * 25 ^ 7 * FsumVal * 10 ^ 30 ≤
    2310314239391115540403908 * (12 ^ 7 * 64 * 48 * 49 * (32 * lcm61) * cardShell ^ 7) := by
  decide +kernel

/-- The chord of `cosh` through `32`, for `r = 5119/5000`, cleared of denominators. -/
theorem chord32 : ∀ v, v < 33 →
    32 ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ 32 * 5000 ^ 32) ≤
      v ^ 2 * (5119 ^ 32 - 5000 ^ 32) ^ 2 * (5119 ^ v * 5000 ^ v) := by decide +kernel

/-- The chord of `cosh` through `62`. -/
theorem chord62 : ∀ v, v < 63 →
    62 ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ 62 * 5000 ^ 62) ≤
      v ^ 2 * (5119 ^ 62 - 5000 ^ 62) ^ 2 * (5119 ^ v * 5000 ^ v) := by decide +kernel

/-- `5119^2112` times the sum of `r^(-n)` over the 128 thresholds `n = 1985, …, 2112`. -/
def Rn : ℕ :=
  sumTo 64 fun v => 5000 ^ (2048 - v) * 5119 ^ (64 + v) + 5000 ^ (2049 + v) * 5119 ^ (63 - v)

/-- The intercept `Cc` against its exact value. -/
theorem C_nat :
    128 * 25 ^ 7 * Rn * (8 * 3844 * (5119 ^ 62 * 5000 ^ 62) + 217 * (5119 ^ 62 - 5000 ^ 62) ^ 2) *
        10 ^ 30 ≤
      74939069741553 * (12 ^ 7 * 64 * 5119 ^ 2112 * (8 * 3844 * (5119 ^ 62 * 5000 ^ 62))) := by
  decide +kernel

/-- The slope `Mc` against its exact value. -/
theorem M_nat : (5119 ^ 32 - 5000 ^ 32) ^ 2 * 10 ^ 30 ≤
    323584740045928169205139 * (2 * (5119 ^ 32 * 5000 ^ 32) * (1024 * 7 * 128)) := by decide +kernel

/-- The second ceiling at the cut `361267` is below the first. -/
theorem cut_nat : 74939069741553 * (10 ^ 30 + 323584740045928169205139 * 361267) ^ 217 ≤
    2310314239391115540403908 * (10 ^ 30) ^ 217 := by decide +kernel

end Numbers

end Enc

end AkitaOffset
