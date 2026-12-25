import Mathlib

/-! The numerics of the one-attempt range bound at L3, `π_3 ≤ 0.119194` (`offset/hr.md`
Theorem 3.6), as a kernel computation on packed natural numbers.

Source of the mathematics: `offset/hr.md` Section 3 (Lemmas 3.2, 3.3, Theorem 3.6); the program is
`offset/hr/annealed.c`. The `Pack` section is copied unchanged from `PackedConv.lean`, because the
check script takes one file. This file is assembled by `pi3/gen.py` from `pi3/parts/` and
`pi3/total.lean.in`.

What is proved here.
* `rowGF cnt tot k` is the row law on colex cylinders `0..7` as a weighted count: the coefficient
  of `z^31` in the product over the 80 packing units of the unit factors `fac` (hit patterns
  allowed by the cylinder, pair units, fair signs, digit counts `cnt`).
* `rowR_eq`: the kernel's packed row for uniform digits is `⌈rowGF cntU 16 k / 2^678⌉` slot by
  slot (`rowGF_le_rowP`), computed exactly and rounded up once.
* `hazard_sound`, `coeff_sound`: for each coefficient `k` whose check `chkK k` passes, the hazard
  constants `sup_y P[X + U ≥ 496 - y] e^{-h y}` and `sup_y P[X + U ≤ -529 + y] e^{-h y}` of the
  packed law of four plus five or six uniform-digit rows and the offset are at most the tabulated
  constants, with `e^{±h}` bounded in Lean (`exp_bounds`).
* `chk_all`: all 128 coefficients pass. `total_le`: the tabulated constants, the bounds `psiN`,
  `binN` for `Ψ(h)` and `Bin_k(h)`, the factors `r6`, `r5` and the charge `12 lateW / 2^98` sum to
  at most `0.119194`.

What is not proved here: that the exact field-digit row laws `rowGF (field counts) Q k` are at
most `(2^32 / Q)^62` times the uniform-digit law coefficientwise (each field digit has probability
at most `2^28 / Q`), the passage from `coeff_sound` and `total_le` to the real-valued sum over the
positions, and the identification of `rowGF` with the sum over supports (`hr.md` Lemma 3.2). -/

open Finset Polynomial

set_option exponentiation.threshold 2048

namespace Pi3

section Pack

variable {α α' : Type*}

/-- The packed number of the weighted family `(s, w, g)` in base `β`. -/
def pack (β : ℕ) (s : Finset α) (w g : α → ℕ) : ℕ := ∑ a ∈ s, w a * β ^ g a

theorem pack_congr {β : ℕ} {s s' : Finset α} {w g g' : α → ℕ} (hs : s = s')
    (hg : ∀ a ∈ s', g a = g' a) : pack β s w g = pack β s' w g' := by
  subst hs
  exact sum_congr rfl fun a ha => by rw [hg a ha]

theorem pack_split (β : ℕ) (s : Finset α) (w g : α → ℕ)
    (t : ℕ) [DecidablePred fun a => g a < t] [DecidablePred fun a => t ≤ g a] :
    pack β s w g = pack β (s.filter fun a => g a < t) w g +
      β ^ t * pack β (s.filter fun a => t ≤ g a) w (fun a => g a - t) := by
  unfold pack
  rw [← sum_filter_add_sum_filter_not s (fun a => g a < t)]
  congr 1
  rw [mul_sum]
  have hf : (s.filter fun a => ¬ g a < t) = s.filter fun a => t ≤ g a :=
    filter_congr fun a _ => not_lt
  rw [hf]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_filter.mp ha).2
  rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' h]

theorem pack_lt_pow {β : ℕ} (s : Finset α) (w g : α → ℕ) (n : ℕ) (hg : ∀ a ∈ s, g a < n)
    (hw : ∑ a ∈ s, w a < β) : pack β s w g < β ^ n := by
  classical
  induction n generalizing s with
  | zero =>
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [pack]
  | succ n ih =>
    have hlow : pack β (s.filter fun a => g a < n) w g < β ^ n :=
      ih _ (fun a ha => (mem_filter.mp ha).2)
        ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    have hhigh : pack β (s.filter fun a => n ≤ g a) w (fun a => g a - n) ≤ β - 1 := by
      have h1 : pack β (s.filter fun a => n ≤ g a) w (fun a => g a - n) =
          ∑ a ∈ s.filter fun a => n ≤ g a, w a := by
        refine sum_congr rfl fun a ha => ?_
        have h := mem_filter.mp ha
        have : g a - n = 0 := by have := hg a h.1; omega
        show w a * β ^ (g a - n) = w a
        rw [this, pow_zero, mul_one]
      have h2 : ∑ a ∈ s.filter (fun a => n ≤ g a), w a ≤ ∑ a ∈ s, w a :=
        sum_le_sum_of_subset (filter_subset _ _)
      omega
    rw [pack_split β s w g n]
    obtain ⟨c, rfl⟩ : ∃ c, β = c + 1 := ⟨β - 1, by omega⟩
    calc _ < (c + 1) ^ n + (c + 1) ^ n * c :=
          add_lt_add_of_lt_of_le hlow (Nat.mul_le_mul_left _ hhigh)
      _ = (c + 1) ^ (n + 1) := by ring

theorem pack_div [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (t : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g / β ^ t = pack β (s.filter fun a => t ≤ g a) w (fun a => g a - t) := by
  have hlow : pack β (s.filter fun a => g a < t) w g < β ^ t :=
    pack_lt_pow _ w g t (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pack_split β s w g t, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < β) t),
    Nat.div_eq_of_lt hlow, zero_add]

theorem pack_mod [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (n : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g % β ^ n = pack β (s.filter fun a => g a < n) w g := by
  have hlow : pack β (s.filter fun a => g a < n) w g < β ^ n :=
    pack_lt_pow _ w g n (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pack_split β s w g n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

theorem pack_mod_pred {β : ℕ} (hβ : 1 ≤ β) (s : Finset α) (w g : α → ℕ) :
    pack β s w g % (β - 1) = (∑ a ∈ s, w a) % (β - 1) := by
  have h1 : ((β : ℕ) : ZMod (β - 1)) = 1 := by
    have h : (1 : ℕ) ≡ β [MOD β - 1] := (Nat.modEq_iff_dvd' hβ).2 dvd_rfl
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).symm
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  simp [pack, h1]

/-- A tail weight of a packed family is one division and one remainder. -/
theorem tail_weight [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (t : ℕ)
    (hw : ∑ a ∈ s, w a + 1 < β) :
    pack β s w g / β ^ t % (β - 1) = ∑ a ∈ s.filter fun a => t ≤ g a, w a := by
  rw [pack_div s w g t (by omega), pack_mod_pred (by omega)]
  refine Nat.mod_eq_of_lt ?_
  have : ∑ a ∈ s.filter (fun a => t ≤ g a), w a ≤ ∑ a ∈ s, w a :=
    sum_le_sum_of_subset (filter_subset _ _)
  omega

end Pack

/-! ### Digits of a packed number -/

section Digits

/-- Digits `t, …, t + m - 1` of a packed number, after an optional truncation to `N` digits. -/
theorem pack_window {β : ℕ} (a : ℕ → ℕ) (n N t m : ℕ) (hn : t + m ≤ n) (hN : t + m ≤ N)
    (hw : ∑ i ∈ range n, a i < β) :
    pack β (range n) a id % β ^ N / β ^ t % β ^ m = pack β (range m) (fun i => a (t + i)) id := by
  have h1 := (sum_le_sum_of_subset (f := a) (filter_subset (fun i => id i < N) (range n))).trans_lt hw
  have h2 := (sum_le_sum_of_subset (f := a)
    (filter_subset (fun i => t ≤ id i) ((range n).filter fun i => id i < N))).trans_lt h1
  rw [pack_mod _ _ _ _ hw, pack_div _ _ _ _ h1, pack_mod _ _ _ _ h2]
  unfold pack
  refine sum_nbij' (fun i => i - t) (fun j => t + j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range, id] at hi ⊢
    exact hi.2
  · intro j hj
    simp only [mem_filter, mem_range, id] at hj ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_range, id] at hi
    omega
  · intro j _
    simp
  · intro i hi
    simp only [mem_filter, mem_range, id] at hi
    simp only [id]
    rw [Nat.add_sub_cancel' hi.1.2]

theorem pack_range_succ (β : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    pack β (range (n + 1)) a id = a 0 + β * pack β (range n) (fun i => a (i + 1)) id := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [id, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-- Reads `n` digits in base `β`, divides each by `2 ^ r` rounding up, writes them in base `γ`. -/
def repackUp (β γ r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, M => (M % β + (2 ^ r - 1)) / 2 ^ r + γ * repackUp β γ r n (M / β)

theorem repackUp_pack {β : ℕ} (γ r : ℕ) (n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, a i < β) :
    repackUp β γ r n (pack β (range n) a id) =
      pack γ (range n) (fun i => (a i + (2 ^ r - 1)) / 2 ^ r) id := by
  induction n generalizing a with
  | zero => simp [repackUp, pack]
  | succ n ih =>
    have h0 := ha 0 (Nat.succ_pos n)
    have hβ : 0 < β := by omega
    rw [pack_range_succ, pack_range_succ, repackUp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      Nat.add_mul_div_left _ _ hβ, Nat.div_eq_of_lt h0, zero_add,
      ih (fun i => a (i + 1)) fun i hi => ha (i + 1) (by omega)]

theorem ceil_shift_le (x r : ℕ) : x ≤ 2 ^ r * ((x + (2 ^ r - 1)) / 2 ^ r) := by
  have hp : 0 < 2 ^ r := by positivity
  have h := Nat.div_add_mod (x + (2 ^ r - 1)) (2 ^ r)
  have := Nat.mod_lt (x + (2 ^ r - 1)) hp
  omega

/-- A polynomial with natural coefficients, evaluated at `β`, is the packed number of its
coefficients. -/
theorem eval_eq_pack (q : ℕ[X]) (β n : ℕ) (hn : q.natDegree < n) :
    q.eval β = pack β (range n) q.coeff id := by
  rw [eval_eq_sum_range' hn]
  rfl

theorem sum_coeff_eq_eval_one (q : ℕ[X]) (n : ℕ) (hn : q.natDegree < n) :
    ∑ i ∈ range n, q.coeff i = q.eval 1 := by
  rw [eval_eq_sum_range' hn]
  simp

end Digits

/-! ### The computation

One packing unit is a single coordinate (units `0..31`) or a pair of coordinates (units `32..79`),
as in `pack_tensor_base_lift_i8_digits`. A coordinate has status 0 (excluded), 1 (ground) or
2 (fixed) under a colex cylinder. `fac` is the generating function of one unit in the hit marker
`z`: `c0 + z c1 + z^2 c2`, summed over the hit patterns that the statuses allow, where a hit
single carries `±d`, a pair hit at its first coordinate `±(a + b)`, at its second `±(b - a)`, and at
both `±(a + b) ± (b - a)`. Values are shifted by 16 per hit. Counts are over the digits of the unit
and one sign per coordinate. -/

def W : ℕ := 772
def L : ℕ := 1024
def NL : ℕ := 32
def W2 : ℕ := 640
def RS : ℕ := 678

def ksum {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => ksum f n + f n

theorem ksum_eq_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ksum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ksum]
  | succ n ih => rw [ksum, ih, sum_range_succ]

theorem map_ksum {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (f : ℕ → R) (n : ℕ) :
    φ (ksum f n) = ksum (fun i => φ (f i)) n := by
  induction n with
  | zero => simp [ksum]
  | succ n ih => simp [ksum, ih]

section Kernels

variable {R : Type*} [Semiring R] (cnt : ℕ → ℕ) (tot : ℕ) (x : R)

/-- A hit single: `∑ d, cnt d * (x^(16 + d) + x^(16 - d))`, digit index `j` is the digit `j - 8`. -/
def kS : R := ksum (fun j => (cnt j : R) * (x ^ (8 + j) + x ^ (24 - j))) 16

/-- A pair hit at its first coordinate, value `±(a + b)`. -/
def kA : R :=
  ksum (fun j => ksum (fun i => ((cnt j * cnt i : ℕ) : R) * (x ^ (j + i) + x ^ (32 - j - i))) 16) 16

/-- A pair hit at its second coordinate, value `±(b - a)`. -/
def kB : R :=
  ksum (fun j => ksum (fun i => ((cnt j * cnt i : ℕ) : R) *
    (x ^ (16 + i - j) + x ^ (16 + j - i))) 16) 16

/-- A pair hit at both coordinates, value `±(a + b) ± (b - a)`, shifted by 32. -/
def kT : R :=
  ksum (fun j => ksum (fun i => ((cnt j * cnt i : ℕ) : R) *
    (x ^ (16 + 2 * i) + x ^ (48 - 2 * i) + x ^ (16 + 2 * j) + x ^ (48 - 2 * j))) 16) 16

def fac (u s1 s2 : ℕ) : R × R × R :=
  if u < 32 then
    (if s1 = 2 then 0 else ((2 * tot : ℕ) : R), if s1 = 0 then 0 else kS cnt x, 0)
  else
    (if s1 = 2 ∨ s2 = 2 then 0 else ((4 * tot ^ 2 : ℕ) : R),
      (if s1 = 0 ∨ s2 = 2 then 0 else 2 * kA cnt x) + (if s2 = 0 ∨ s1 = 2 then 0 else 2 * kB cnt x),
      if s1 = 0 ∨ s2 = 0 then 0 else kT cnt x)

variable {S : Type*} [Semiring S] (φ : R →+* S)

theorem map_kS : φ (kS cnt x) = kS cnt (φ x) := by simp [kS, map_ksum]
theorem map_kA : φ (kA cnt x) = kA cnt (φ x) := by simp [kA, map_ksum]
theorem map_kB : φ (kB cnt x) = kB cnt (φ x) := by simp [kB, map_ksum]
theorem map_kT : φ (kT cnt x) = kT cnt (φ x) := by simp [kT, map_ksum]

theorem map_fac (u s1 s2 : ℕ) :
    fac cnt tot (φ x) u s1 s2 = (φ (fac cnt tot x u s1 s2).1, φ (fac cnt tot x u s1 s2).2.1,
      φ (fac cnt tot x u s1 s2).2.2) := by
  unfold fac
  split_ifs <;> simp [map_kS, map_kA, map_kB, map_kT, map_ofNat]

end Kernels

/-- Uniform digits on `[-8, 7]` (`U16`). -/
def cntU : ℕ → ℕ := fun _ => 1

/-- The first eight colex cylinders of the first `2^98` supports: cylinder `c` fixes the indices
`cylFixed c` and takes `31 - c` of the indices below `cylA c`. -/
def cylA : ℕ → ℕ
  | 0 => 126 | 1 => 122 | 2 => 121 | 3 => 114 | 4 => 104 | 5 => 100 | 6 => 92 | _ => 91

def cylFixed (c : ℕ) : List ℕ := [126, 122, 121, 114, 104, 100, 92].take c

/-- Status of coordinate `x` for coefficient `k` under cylinder `c`: the support index that hits
`x` is `k - x mod 128`. -/
def status (c k x : ℕ) : ℕ :=
  if (k + 128 - x) % 128 ∈ cylFixed c then 2 else if (k + 128 - x) % 128 < cylA c then 1 else 0

def unitX1 (u : ℕ) : ℕ := if u < 16 then u else if u < 32 then u + 48 else u - 16
def unitX2 (u : ℕ) : ℕ := if u < 48 then u + 80 else if u < 64 then u + 48 else u + 16

def stepF (acc : ℕ) (f : ℕ × ℕ × ℕ) : ℕ :=
  (acc * f.1 + (acc * f.2.1) <<< (W * L) + (acc * f.2.2) <<< (2 * W * L)) % (2 ^ W) ^ (L * NL)

def step (c k : ℕ) (acc u : ℕ) : ℕ :=
  match fac cntU 16 (2 ^ W) u (status c k (unitX1 u)) (status c k (unitX2 u)) with
  | (c0, c1, c2) =>
    (acc * c0 + (acc * c1) <<< (W * L) + (acc * c2) <<< (2 * W * L)) % (2 ^ W) ^ (L * NL)

def chain (c k n : ℕ) : ℕ := (List.range n).foldl (step c k) 1

def slice (c k : ℕ) : ℕ := chain c k 80 / (2 ^ W) ^ (L * 31) % (2 ^ W) ^ L

/-- The packed row law for uniform digits, rounded up to 60 fractional bits. -/
def rowR (k : ℕ) : ℕ := repackUp (2 ^ W) (2 ^ W2) RS L (ksum (fun c => slice c k) 8)

/-! ### The laws -/

/-- The unit factor as a polynomial in the hit marker (outer variable) over value polynomials. -/
noncomputable def ufacY (cnt : ℕ → ℕ) (tot u s1 s2 : ℕ) : ℕ[X][X] :=
  C (fac cnt tot (X : ℕ[X]) u s1 s2).1 + C (fac cnt tot (X : ℕ[X]) u s1 s2).2.1 * X +
    C (fac cnt tot (X : ℕ[X]) u s1 s2).2.2 * X ^ 2

noncomputable def cylY (cnt : ℕ → ℕ) (tot c k n : ℕ) : ℕ[X][X] :=
  ∏ u ∈ range n, ufacY cnt tot u (status c k (unitX1 u)) (status c k (unitX2 u))

/-- Weighted count of the supports of cylinder `c` (31 hits), digits and signs with row value
`v`, at exponent `v + 496`. The total weight of one support is `(2 * tot) ^ 128`. -/
noncomputable def cylGF (cnt : ℕ → ℕ) (tot c k : ℕ) : ℕ[X] := (cylY cnt tot c k 80).coeff 31

/-- The row law on cylinders `0..7`: `P(row = v) = (rowGF).coeff (v + 496) / (2^98 (2 tot)^128)`. -/
noncomputable def rowGF (cnt : ℕ → ℕ) (tot k : ℕ) : ℕ[X] := ∑ c ∈ range 8, cylGF cnt tot c k

/-- Packing: the hit marker becomes `X ^ L`, then `X` becomes `2 ^ W`. -/
noncomputable def pk (G : ℕ[X][X]) : ℕ[X] := G.eval (X ^ L)

theorem step_eq (c k acc u : ℕ) : step c k acc u =
    stepF acc (fac cntU 16 (2 ^ W) u (status c k (unitX1 u)) (status c k (unitX2 u))) := rfl

theorem stepF_eq (acc : ℕ) (f : ℕ × ℕ × ℕ) : stepF acc f =
    acc * (f.1 + f.2.1 * (2 ^ W) ^ L + f.2.2 * ((2 ^ W) ^ L) ^ 2) % (2 ^ W) ^ (L * NL) := by
  have h1 : 2 ^ (W * L) = (2 ^ W) ^ L := pow_mul 2 W L
  have h2 : 2 ^ (2 * W * L) = ((2 ^ W) ^ L) ^ 2 := by
    rw [mul_assoc, mul_comm 2 (W * L), pow_mul, pow_mul]
  unfold stepF
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, h1, h2, mul_add, mul_add, mul_assoc, mul_assoc]

theorem eval_ufacY (u s1 s2 : ℕ) : ((pk (ufacY cntU 16 u s1 s2)).eval (2 ^ W)) =
    (fac cntU 16 (2 ^ W) u s1 s2).1 + (fac cntU 16 (2 ^ W) u s1 s2).2.1 * (2 ^ W) ^ L +
      (fac cntU 16 (2 ^ W) u s1 s2).2.2 * ((2 ^ W) ^ L) ^ 2 := by
  have h := map_fac cntU 16 (X : ℕ[X]) (evalRingHom (2 ^ W)) u s1 s2
  simp only [coe_evalRingHom, eval_X] at h
  rw [h]
  simp [pk, ufacY]

theorem one_lt_trunc : (1 : ℕ) < (2 ^ W) ^ (L * NL) :=
  Nat.one_lt_pow (by unfold L NL; decide) (Nat.one_lt_pow (by unfold W; decide) (by decide))

theorem pk_cylY_zero (c k : ℕ) : (pk (cylY cntU 16 c k 0)).eval (2 ^ W) = 1 := by simp [cylY, pk]

theorem chain_zero (c k : ℕ) : chain c k 0 = 1 := rfl

theorem chain_base (c k : ℕ) :
    chain c k 0 = (pk (cylY cntU 16 c k 0)).eval (2 ^ W) % (2 ^ W) ^ (L * NL) := by
  rw [chain_zero, pk_cylY_zero, Nat.mod_eq_of_lt one_lt_trunc]

theorem chain_succ (c k n : ℕ) : chain c k (n + 1) = step c k (chain c k n) n := by
  unfold chain
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem pk_cylY_succ (c k n : ℕ) : pk (cylY cntU 16 c k (n + 1)) = pk (cylY cntU 16 c k n) *
    pk (ufacY cntU 16 n (status c k (unitX1 n)) (status c k (unitX2 n))) := by
  simp only [cylY, pk, prod_range_succ, eval_mul]

theorem chain_step (c k n : ℕ)
    (ih : chain c k n = (pk (cylY cntU 16 c k n)).eval (2 ^ W) % (2 ^ W) ^ (L * NL)) :
    chain c k (n + 1) = (pk (cylY cntU 16 c k (n + 1))).eval (2 ^ W) % (2 ^ W) ^ (L * NL) := by
  rw [chain_succ, step_eq, stepF_eq, ih, Nat.mod_mul_mod, pk_cylY_succ, eval_mul, eval_ufacY]

/-- The fold over the units is the packed product of the unit factors, truncated to `NL` levels. -/
theorem chain_eq (c k n : ℕ) :
    chain c k n = (pk (cylY cntU 16 c k n)).eval (2 ^ W) % (2 ^ W) ^ (L * NL) := by
  induction n with
  | zero => exact chain_base c k
  | succ n ih => exact chain_step c k n ih

/-! ### The hazard check on the packed law of `X + U`

`X` is the sum of `rows` independent offset rows and `U` is uniform on `[-16, 15]`. The packed
number has one slot of `W2` bits per value, value `v` at slot `v + 496 rows + 16`, and scale
`σ = 2^(60 rows) * 32`. -/

def xNum (r rows : ℕ) : ℕ := r ^ rows * ksum (fun j => (2 ^ W2) ^ j) 32

def upT (X t : ℕ) : ℕ := X / (2 ^ W2) ^ t % (2 ^ W2 - 1)
def loT (X t : ℕ) : ℕ := X % (2 ^ W2) ^ (t + 1) % (2 ^ W2 - 1)

/-- Block `[t, t + wd)` of the upper-tail hazard: `T(t) e^{h (t + wd - 1 - τ)} ≤ c σ`, with
`e^h ≤ ep / 2^64`, `e^{-h} ≤ em / 2^64` and `c = cN / 2^100`. -/
def okUp (X τ σ em ep cN t wd : ℕ) : Bool :=
  if τ ≤ t + wd - 1 then
    upT X t * ep ^ (t + wd - 1 - τ) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (t + wd - 1 - τ))
  else upT X t * em ^ (τ - (t + wd - 1)) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (τ - (t + wd - 1)))

/-- Block `[t, t + wd)` of the lower-tail hazard. -/
def okLo (X τ σ em ep cN t wd : ℕ) : Bool :=
  if τ ≤ t then loT X (t + wd - 1) * em ^ (t - τ) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (t - τ))
  else loT X (t + wd - 1) * ep ^ (τ - t) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (τ - t))

def chkBlocks (ok : ℕ → ℕ → Bool) (start wd cnt : ℕ) : Bool :=
  (List.range cnt).all fun i => ok (start + i * wd) wd

/-- Blocks of width 16 below `τ - 240`, single slots on the next 512, blocks of width 16 above. -/
def chkAll (ok : ℕ → ℕ → Bool) (τ n : ℕ) : Bool :=
  chkBlocks ok 0 16 ((τ - 240) / 16) && chkBlocks ok (16 * ((τ - 240) / 16)) 1 512 &&
    chkBlocks ok (16 * ((τ - 240) / 16) + 512) 16 ((n - (16 * ((τ - 240) / 16) + 512)) / 16 + 1)

/-- `2^64 e^h` and `2^64 e^{-h}` rounded up, for `h = hn / 1000`. -/
def epN : ℕ → ℕ
  | 43 => 19257255175157411340 | 46 => 19315113685053849172 | _ => 19334438459515735070
def emN : ℕ → ℕ
  | 43 => 17670346257858925214 | 46 => 17617414656186555438 | _ => 17599806047302196160

def hazardOk (X rows hn cp cm : ℕ) : Bool :=
  chkAll (okUp X (496 * rows + 512) (2 ^ (60 * rows) * 32) (emN hn) (epN hn) cp) (496 * rows + 512)
      (1024 * rows + 32) &&
    chkAll (okLo X (496 * rows - 513) (2 ^ (60 * rows) * 32) (emN hn) (epN hn) cm) (496 * rows - 513)
      (1024 * rows + 32)

/-- The whole check for one coefficient `k`: the mass of the rounded row, six field rows at
`h = 0.043`, five field rows at `h = h1 / 1000` and at `h = 0.047`. -/
def chkRow (r h1 cp0 cm0 cp1 cm1 cp2 cm2 : ℕ) : Bool :=
  decide (r % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024) && hazardOk (xNum r 10) 10 43 cp0 cm0 &&
    hazardOk (xNum r 9) 9 h1 cp1 cm1 && hazardOk (xNum r 9) 9 47 cp2 cm2

/-! ### From the packed chain to the cylinder polynomial -/

/-- The coefficient of `z^m` has value degree at most `32 m`. -/
def Bd (G : ℕ[X][X]) : Prop := ∀ m, (G.coeff m).natDegree ≤ 32 * m

theorem Bd.mul {G H : ℕ[X][X]} (hG : Bd G) (hH : Bd H) : Bd (G * H) := by
  intro m
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  have h1 := hG p.1
  have h2 := hH p.2
  exact natDegree_mul_le.trans (by omega)

theorem Bd.one : Bd 1 := by
  intro m
  rw [coeff_one]
  split_ifs <;> simp

theorem natDegree_ksum_le (f : ℕ → ℕ[X]) (n d : ℕ) (h : ∀ i < n, (f i).natDegree ≤ d) :
    (ksum f n).natDegree ≤ d := by
  induction n with
  | zero => simp [ksum]
  | succ n ih =>
    rw [ksum]
    exact natDegree_add_le_of_degree_le (ih fun i hi => h i (by omega)) (h n (by omega))

theorem deg_term (c a b d : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    ((c : ℕ[X]) * (X ^ a + X ^ b)).natDegree ≤ d := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact natDegree_add_le_of_degree_le ((natDegree_X_pow_le a).trans ha)
    ((natDegree_X_pow_le b).trans hb)

theorem deg_term4 (c a b e f d : ℕ) (ha : a ≤ d) (hb : b ≤ d) (he : e ≤ d) (hf : f ≤ d) :
    ((c : ℕ[X]) * (X ^ a + X ^ b + X ^ e + X ^ f)).natDegree ≤ d := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_X_pow_le a).trans ha)
      ((natDegree_X_pow_le b).trans hb)) ((natDegree_X_pow_le e).trans he))
    ((natDegree_X_pow_le f).trans hf)

theorem deg_kS (cnt : ℕ → ℕ) : (kS cnt (X : ℕ[X])).natDegree ≤ 32 :=
  natDegree_ksum_le _ _ _ fun j hj => deg_term _ _ _ _ (by omega) (by omega)

theorem deg_kA (cnt : ℕ → ℕ) : (kA cnt (X : ℕ[X])).natDegree ≤ 32 :=
  natDegree_ksum_le _ _ _ fun j hj => natDegree_ksum_le _ _ _ fun i hi =>
    deg_term _ _ _ _ (by omega) (by omega)

theorem deg_kB (cnt : ℕ → ℕ) : (kB cnt (X : ℕ[X])).natDegree ≤ 32 :=
  natDegree_ksum_le _ _ _ fun j hj => natDegree_ksum_le _ _ _ fun i hi =>
    deg_term _ _ _ _ (by omega) (by omega)

theorem deg_kT (cnt : ℕ → ℕ) : (kT cnt (X : ℕ[X])).natDegree ≤ 64 :=
  natDegree_ksum_le _ _ _ fun j hj => natDegree_ksum_le _ _ _ fun i hi =>
    deg_term4 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem deg_ite (p : Prop) [Decidable p] (q : ℕ[X]) (d : ℕ) (h : q.natDegree ≤ d) :
    (if p then 0 else q).natDegree ≤ d := by
  split_ifs <;> simp [h]

theorem deg_two_mul (q : ℕ[X]) (d : ℕ) (h : q.natDegree ≤ d) : (2 * q).natDegree ≤ d := by
  have h2 : (2 : ℕ[X]).natDegree = 0 := by simp
  have := natDegree_mul_le (p := (2 : ℕ[X])) (q := q)
  omega

theorem coeff_ufacY (cnt : ℕ → ℕ) (tot u s1 s2 m : ℕ) : (ufacY cnt tot u s1 s2).coeff m =
    if m = 0 then (fac cnt tot (X : ℕ[X]) u s1 s2).1
    else if m = 1 then (fac cnt tot (X : ℕ[X]) u s1 s2).2.1
    else if m = 2 then (fac cnt tot (X : ℕ[X]) u s1 s2).2.2 else 0 := by
  unfold ufacY
  rcases m with _ | _ | _ | m <;> simp [coeff_X, coeff_X_pow]

theorem deg_fac (cnt : ℕ → ℕ) (tot u s1 s2 : ℕ) :
    (fac cnt tot (X : ℕ[X]) u s1 s2).1.natDegree ≤ 0 ∧
      (fac cnt tot (X : ℕ[X]) u s1 s2).2.1.natDegree ≤ 32 ∧
      (fac cnt tot (X : ℕ[X]) u s1 s2).2.2.natDegree ≤ 64 := by
  unfold fac
  by_cases hu : u < 32
  · simp only [hu, ↓reduceIte]
    exact ⟨deg_ite _ _ _ (natDegree_natCast _).le, deg_ite _ _ _ (deg_kS _), by simp⟩
  · simp only [hu, ↓reduceIte]
    exact ⟨deg_ite _ _ _ (natDegree_natCast _).le, natDegree_add_le_of_degree_le
      (deg_ite _ _ _ (deg_two_mul _ _ (deg_kA _))) (deg_ite _ _ _ (deg_two_mul _ _ (deg_kB _))),
      deg_ite _ _ _ (deg_kT _)⟩

theorem bd_ufacY (cnt : ℕ → ℕ) (tot u s1 s2 : ℕ) : Bd (ufacY cnt tot u s1 s2) := by
  intro m
  obtain ⟨h1, h2, h3⟩ := deg_fac cnt tot u s1 s2
  rw [coeff_ufacY]
  split_ifs with a b c
  · omega
  · omega
  · omega
  · simp

theorem bd_cylY (cnt : ℕ → ℕ) (tot c k n : ℕ) : Bd (cylY cnt tot c k n) :=
  prod_induction _ Bd (fun _ _ => Bd.mul) Bd.one fun _ _ => bd_ufacY _ _ _ _ _

/-- Level 31 of the packed polynomial is the coefficient of `z^31`. -/
theorem coeff_pk (G : ℕ[X][X]) (hG : Bd G) (i : ℕ) (hi : i < L) :
    (pk G).coeff (L * 31 + i) = (G.coeff 31).coeff i := by
  unfold pk
  unfold L at hi ⊢
  have hmax := le_max_right G.natDegree 31
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left G.natDegree 31)), finsetSum_coeff,
    sum_eq_single 31]
  · rw [← pow_mul, coeff_mul_X_pow']
    simp
  · intro m _ hm
    rw [← pow_mul, coeff_mul_X_pow']
    split_ifs with h
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have := hG m
      omega
    · rfl
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem kS_one : kS cntU (1 : ℕ) = 32 := by decide +kernel
theorem kA_one : kA cntU (1 : ℕ) = 512 := by decide +kernel
theorem kB_one : kB cntU (1 : ℕ) = 512 := by decide +kernel
theorem kT_one : kT cntU (1 : ℕ) = 1024 := by decide +kernel

theorem mass_ufacY (u s1 s2 : ℕ) :
    (pk (ufacY cntU 16 u s1 s2)).eval 1 ≤ if u < 32 then 64 else 4096 := by
  have h := map_fac cntU 16 (X : ℕ[X]) (evalRingHom 1) u s1 s2
  simp only [coe_evalRingHom, eval_X] at h
  have e : (pk (ufacY cntU 16 u s1 s2)).eval 1 = (fac cntU 16 (1 : ℕ) u s1 s2).1 +
      (fac cntU 16 (1 : ℕ) u s1 s2).2.1 + (fac cntU 16 (1 : ℕ) u s1 s2).2.2 := by
    rw [h]
    simp [pk, ufacY]
  rw [e]
  unfold fac
  simp only [kS_one, kA_one, kB_one, kT_one, Nat.cast_id]
  split_ifs <;> simp

theorem mass_cylY (c k : ℕ) : (pk (cylY cntU 16 c k 80)).eval 1 ≤ 2 ^ 768 := by
  have h : (pk (cylY cntU 16 c k 80)).eval 1 ≤ ∏ u ∈ range 80, (if u < 32 then 64 else 4096 : ℕ) := by
    simp only [cylY, pk, eval_prod]
    exact prod_le_prod fun u _ => mass_ufacY u _ _
  exact h.trans (by decide +kernel)

theorem coeff_le_eval_one (q : ℕ[X]) (j : ℕ) : q.coeff j ≤ q.eval 1 := by
  by_cases hj : j ≤ q.natDegree
  · rw [← sum_coeff_eq_eval_one q (q.natDegree + 1) (Nat.lt_succ_self _)]
    exact single_le_sum (f := q.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

/-- **The kernel's slice is the packed cylinder law.** -/
theorem slice_eq (c k : ℕ) :
    slice c k = pack (2 ^ W) (range L) (cylGF cntU 16 c k).coeff id := by
  have hdeg : (pk (cylY cntU 16 c k 80)).natDegree <
      max ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL) := by
    have := le_max_left ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL)
    omega
  have hbig : L * 31 + L ≤ max ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL) := by
    have := le_max_right ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL)
    unfold L NL at this ⊢
    omega
  have hmass : ∑ i ∈ range (max ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL)),
      (pk (cylY cntU 16 c k 80)).coeff i < 2 ^ W := by
    rw [sum_coeff_eq_eval_one _ _ hdeg]
    exact (mass_cylY c k).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold W; decide))
  unfold slice
  rw [chain_eq, eval_eq_pack _ (2 ^ W) _ hdeg,
    pack_window _ _ (L * NL) (L * 31) L hbig (by unfold L NL; omega) hmass]
  exact sum_congr rfl fun i hi => by
    dsimp only
    rw [coeff_pk _ (bd_cylY _ _ _ _ _) i (mem_range.mp hi)]
    rfl

/-- The rounded-up digit of the row law: `⌈rowGF_i / 2^678⌉`, so the scale is `2^60`. -/
noncomputable def rowDig (k i : ℕ) : ℕ := ((rowGF cntU 16 k).coeff i + (2 ^ RS - 1)) / 2 ^ RS

theorem rowGF_coeff_lt (k i : ℕ) (hi : i < L) : (rowGF cntU 16 k).coeff i < 2 ^ W := by
  have h : (rowGF cntU 16 k).coeff i ≤ ∑ _c ∈ range 8, 2 ^ 768 := by
    unfold rowGF
    rw [finsetSum_coeff]
    refine sum_le_sum fun c _ => ?_
    unfold cylGF
    rw [← coeff_pk _ (bd_cylY _ _ _ _ _) i hi]
    exact (coeff_le_eval_one _ _).trans (mass_cylY c k)
  refine h.trans_lt ?_
  unfold W
  decide +kernel

/-- **The kernel's row is the packed row law, rounded up.** -/
theorem rowR_eq (k : ℕ) : rowR k = pack (2 ^ W2) (range L) (rowDig k) id := by
  have h : ksum (fun c => slice c k) 8 = pack (2 ^ W) (range L) (rowGF cntU 16 k).coeff id := by
    rw [ksum_eq_sum]
    simp only [slice_eq, pack, rowGF, finsetSum_coeff]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_mul]
  unfold rowR
  rw [h, repackUp_pack _ _ _ _ fun i hi => rowGF_coeff_lt k i hi]
  rfl

/-! ### Soundness of the hazard check -/

/-- Upper and lower tail weights of a polynomial with natural coefficients. -/
noncomputable def upN (q : ℕ[X]) (s : ℕ) : ℕ :=
  ∑ i ∈ (range (q.natDegree + 1)).filter (fun i => s ≤ id i), q.coeff i

noncomputable def loN (q : ℕ[X]) (s : ℕ) : ℕ :=
  ∑ i ∈ (range (q.natDegree + 1)).filter (fun i => id i < s + 1), q.coeff i

theorem upT_eq (q : ℕ[X]) (hm : q.eval 1 + 1 < 2 ^ W2) (s : ℕ) : upT (q.eval (2 ^ W2)) s = upN q s := by
  unfold upT
  rw [eval_eq_pack q _ _ (Nat.lt_add_one _),
    tail_weight _ _ _ _ (by rwa [sum_coeff_eq_eval_one q _ (Nat.lt_add_one _)])]
  rfl

theorem loT_eq (q : ℕ[X]) (hm : q.eval 1 + 1 < 2 ^ W2) (s : ℕ) : loT (q.eval (2 ^ W2)) s = loN q s := by
  have hw : ∑ i ∈ range (q.natDegree + 1), q.coeff i + 1 < 2 ^ W2 := by
    rwa [sum_coeff_eq_eval_one q _ (Nat.lt_add_one _)]
  have hle : loN q s ≤ ∑ i ∈ range (q.natDegree + 1), q.coeff i :=
    sum_le_sum_of_subset (filter_subset _ _)
  unfold loT
  rw [eval_eq_pack q _ _ (Nat.lt_add_one _), pack_mod _ _ _ _ (by omega),
    pack_mod_pred (by omega)]
  exact Nat.mod_eq_of_lt (by unfold loN at hle; omega)

theorem upN_anti (q : ℕ[X]) {s t : ℕ} (h : t ≤ s) : upN q s ≤ upN q t :=
  sum_le_sum_of_subset fun i hi => by
    simp only [mem_filter, id] at hi ⊢
    exact ⟨hi.1, h.trans hi.2⟩

theorem loN_mono (q : ℕ[X]) {s t : ℕ} (h : s ≤ t) : loN q s ≤ loN q t :=
  sum_le_sum_of_subset fun i hi => by
    simp only [mem_filter, id] at hi ⊢
    exact ⟨hi.1, by omega⟩

theorem upN_eq_zero (q : ℕ[X]) {s : ℕ} (h : q.natDegree < s) : upN q s = 0 := by
  unfold upN
  rw [filter_false_of_mem, sum_empty]
  intro i hi
  simp only [mem_range, id] at hi ⊢
  omega

theorem loN_const (q : ℕ[X]) {s : ℕ} (h : q.natDegree ≤ s) : loN q s = loN q q.natDegree := by
  unfold loN
  congr 1
  ext i
  simp only [mem_filter, mem_range, id]
  omega

theorem haz_real (T cN σ a m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ a / 2 ^ 64)
    (hnat : T * a ^ m * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * m)) : (T : ℝ) * x ^ m ≤ cN / 2 ^ 100 * σ := by
  have h1 : (T : ℝ) * a ^ m * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * m) := by exact_mod_cast hnat
  have h2 : (cN : ℝ) / 2 ^ 100 * σ = cN * σ * 2 ^ (64 * m) / 2 ^ 100 / 2 ^ (64 * m) := by
    field_simp
  have h3 : (T : ℝ) * ((a : ℝ) / 2 ^ 64) ^ m = T * a ^ m / 2 ^ (64 * m) := by
    rw [div_pow, ← pow_mul]
    ring
  calc (T : ℝ) * x ^ m ≤ T * ((a : ℝ) / 2 ^ 64) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx m) (Nat.cast_nonneg T)
    _ = T * a ^ m / 2 ^ (64 * m) := h3
    _ ≤ cN / 2 ^ 100 * σ := by
        rw [h2]
        gcongr
        rw [le_div_iff₀ (by positivity)]
        exact h1

section Blocks

variable (q : ℕ[X]) (hm : q.eval 1 + 1 < 2 ^ W2) (τ σ em ep cN : ℕ) (h : ℝ) (hh : 0 ≤ h)
  (hep : Real.exp h ≤ ep / 2 ^ 64) (hem : Real.exp (-h) ≤ em / 2 ^ 64)

include hm hh hep hem

theorem okUp_sound {t wd s : ℕ} (hok : okUp (q.eval (2 ^ W2)) τ σ em ep cN t wd = true)
    (hts : t ≤ s) (hs : s < t + wd) :
    (upN q s : ℝ) * Real.exp (h * ((s : ℝ) - τ)) ≤ cN / 2 ^ 100 * σ := by
  unfold okUp at hok
  rw [upT_eq q hm] at hok
  have hse' : s ≤ t + wd - 1 := by omega
  generalize t + wd - 1 = e at hok hse'
  have hse : (s : ℝ) ≤ (e : ℝ) := by exact_mod_cast hse'
  have h1 : (upN q s : ℝ) * Real.exp (h * ((s : ℝ) - τ)) ≤
      (upN q t : ℝ) * Real.exp (h * ((e : ℝ) - τ)) :=
    mul_le_mul (by exact_mod_cast upN_anti q hts)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hh)) (Real.exp_pos _).le
      (Nat.cast_nonneg _)
  refine h1.trans ?_
  split_ifs at hok with hc
  · have e1 : h * ((e : ℝ) - τ) = ((e - τ : ℕ) : ℝ) * h := by
      rw [Nat.cast_sub hc]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hep (of_decide_eq_true hok)
  · have e1 : h * ((e : ℝ) - τ) = ((τ - e : ℕ) : ℝ) * -h := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hem (of_decide_eq_true hok)

theorem okLo_sound {t wd s : ℕ} (hok : okLo (q.eval (2 ^ W2)) τ σ em ep cN t wd = true)
    (hts : t ≤ s) (hs : s < t + wd) :
    (loN q s : ℝ) * Real.exp (-h * ((s : ℝ) - τ)) ≤ cN / 2 ^ 100 * σ := by
  unfold okLo at hok
  rw [loT_eq q hm] at hok
  have hse' : s ≤ t + wd - 1 := by omega
  generalize t + wd - 1 = e at hok hse'
  have hst : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
  have h1 : (loN q s : ℝ) * Real.exp (-h * ((s : ℝ) - τ)) ≤
      (loN q e : ℝ) * Real.exp (-h * ((t : ℝ) - τ)) :=
    mul_le_mul (by exact_mod_cast loN_mono q hse')
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Nat.cast_nonneg _)
  refine h1.trans ?_
  split_ifs at hok with hc
  · have e1 : -h * ((t : ℝ) - τ) = ((t - τ : ℕ) : ℝ) * -h := by
      rw [Nat.cast_sub hc]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hem (of_decide_eq_true hok)
  · have e1 : -h * ((t : ℝ) - τ) = ((τ - t : ℕ) : ℝ) * h := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hep (of_decide_eq_true hok)

end Blocks

theorem chkBlocks_cover {ok : ℕ → ℕ → Bool} {start wd cnt : ℕ} (hwd : 0 < wd)
    (hc : chkBlocks ok start wd cnt = true) {s : ℕ} (h1 : start ≤ s) (h2 : s < start + cnt * wd) :
    ∃ t, ok t wd = true ∧ t ≤ s ∧ s < t + wd := by
  unfold chkBlocks at hc
  rw [List.all_eq_true] at hc
  have hi : (s - start) / wd < cnt := by
    rw [Nat.div_lt_iff_lt_mul hwd]
    omega
  have hd := Nat.div_add_mod (s - start) wd
  have hmod := Nat.mod_lt (s - start) hwd
  have hmul : (s - start) / wd * wd = wd * ((s - start) / wd) := Nat.mul_comm _ _
  exact ⟨start + (s - start) / wd * wd, hc _ (List.mem_range.mpr hi), by omega, by omega⟩

theorem chkAll_cover {ok : ℕ → ℕ → Bool} {τ n : ℕ} (hc : chkAll ok τ n = true) {s : ℕ} (hs : s < n) :
    ∃ t wd, ok t wd = true ∧ t ≤ s ∧ s < t + wd := by
  unfold chkAll at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  by_cases h1 : s < 16 * ((τ - 240) / 16)
  · obtain ⟨t, ht⟩ := chkBlocks_cover (start := 0) (wd := 16) (cnt := (τ - 240) / 16) (s := s) (by decide) c1
      (Nat.zero_le s) (by omega)
    exact ⟨t, 16, ht⟩
  · by_cases h2 : s < 16 * ((τ - 240) / 16) + 512
    · obtain ⟨t, ht⟩ := chkBlocks_cover (start := 16 * ((τ - 240) / 16)) (wd := 1) (cnt := 512)
        (s := s) (by decide) c2 (by omega) (by omega)
      exact ⟨t, 1, ht⟩
    · have hd := Nat.div_add_mod (n - (16 * ((τ - 240) / 16) + 512)) 16
      have hmod := Nat.mod_lt (n - (16 * ((τ - 240) / 16) + 512)) (by decide : 0 < 16)
      obtain ⟨t, ht⟩ := chkBlocks_cover (start := 16 * ((τ - 240) / 16) + 512) (wd := 16)
        (cnt := (n - (16 * ((τ - 240) / 16) + 512)) / 16 + 1) (s := s) (by decide) c3 (by omega) (by omega)
      exact ⟨t, 16, ht⟩

/-! ### One coefficient: the packed law of `X + U` and its hazard bounds -/

/-- The rounded-up row law as a polynomial: coefficient `i` is `⌈rowGF_i / 2^678⌉`. -/
noncomputable def rowP (k : ℕ) : ℕ[X] := ∑ i ∈ range L, monomial i (rowDig k i)

theorem rowP_eval (k x : ℕ) : (rowP k).eval x = pack x (range L) (rowDig k) id := by
  unfold rowP pack
  rw [← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun i _ => by simp

set_option linter.unusedSimpArgs false in
theorem coeff_rowP (k i : ℕ) : (rowP k).coeff i = if i < L then rowDig k i else 0 := by
  simp [rowP, coeff_monomial, Finsupp.single_apply]

/-- The uniform offset on `[-16, 15]`, shifted by 16. -/
noncomputable def uP : ℕ[X] := ksum (fun j => X ^ j) 32

/-- The rounded-up law of `rows` rows plus the offset: value `v` at exponent
`v + 496 rows + 16`, scale `2^(60 rows) * 32`. -/
noncomputable def xP (k rows : ℕ) : ℕ[X] := rowP k ^ rows * uP

theorem xNum_eq (k rows : ℕ) : xNum (rowR k) rows = (xP k rows).eval (2 ^ W2) := by
  have h := map_ksum (evalRingHom (2 ^ W2)) (fun j => (X : ℕ[X]) ^ j) 32
  simp only [coe_evalRingHom, eval_pow, eval_X] at h
  unfold xNum xP uP
  rw [eval_mul, eval_pow, rowP_eval, ← rowR_eq, h]

theorem rowDig_le (k i : ℕ) (hi : i < L) : rowDig k i ≤ 2 ^ 94 := by
  have hc := rowGF_coeff_lt k i hi
  have hW : (2 : ℕ) ^ W = 2 ^ RS * 2 ^ 94 := by
    unfold W RS
    rw [← pow_add]
  have hp : 0 < 2 ^ RS := by positivity
  rw [hW] at hc
  unfold rowDig
  refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
  rw [Nat.mul_succ]
  generalize 2 ^ RS * 2 ^ 94 = A at hc ⊢
  generalize 2 ^ RS = B at hp ⊢
  omega

theorem rowP_mass (k : ℕ) (hk : rowR k % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024) :
    (rowP k).eval 1 ≤ 2 ^ 60 + 1024 := by
  have hs : ∑ i ∈ range L, rowDig k i ≤ L * 2 ^ 94 :=
    (sum_le_card_nsmul _ _ _ fun i hi => rowDig_le k i (mem_range.mp hi)).trans (by simp)
  have e : (rowP k).eval 1 = ∑ i ∈ range L, rowDig k i := by simp [rowP_eval, pack]
  have hmod := pack_mod_pred (β := 2 ^ W2) Nat.one_le_two_pow (range L) (rowDig k) id
  rw [← rowR_eq, Nat.mod_eq_of_lt (lt_of_le_of_lt hs (by unfold L W2; decide +kernel))] at hmod
  rw [e, ← hmod]
  exact hk

theorem xP_mass (k rows : ℕ) (hr : rows ≤ 10) (hk : rowR k % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024) :
    (xP k rows).eval 1 + 1 < 2 ^ W2 := by
  have hu : uP.eval 1 = 32 := by
    have h := map_ksum (evalRingHom (1 : ℕ)) (fun j => (X : ℕ[X]) ^ j) 32
    simp only [coe_evalRingHom, eval_pow, eval_X, one_pow] at h
    rw [uP, h]
    decide
  have h2 : (rowP k).eval 1 ^ rows ≤ (2 ^ 60 + 1024) ^ 10 :=
    (Nat.pow_le_pow_left (rowP_mass k hk) rows).trans (Nat.pow_le_pow_right (by norm_num) hr)
  have h3 : (2 ^ 60 + 1024) ^ 10 * 32 + 1 < 2 ^ W2 := by
    unfold W2
    decide +kernel
  unfold xP
  rw [eval_mul, eval_pow, hu]
  exact lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_right 32 h2)) h3

theorem xP_deg (k rows : ℕ) : (xP k rows).natDegree < 1024 * rows + 32 := by
  have h1 : (rowP k).natDegree ≤ 1023 :=
    natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (by
      have := mem_range.mp hi
      unfold L at this
      omega)
  have h2 : uP.natDegree ≤ 31 :=
    natDegree_ksum_le _ _ _ fun j hj => (natDegree_X_pow_le j).trans (by omega)
  have h3 := natDegree_mul_le (p := rowP k ^ rows) (q := uP)
  have h4 := natDegree_pow_le (p := rowP k) (n := rows)
  have h5 : rows * (rowP k).natDegree ≤ rows * 1023 := Nat.mul_le_mul_left _ h1
  unfold xP
  omega

/-- **Hazard bounds for one coefficient.** If the kernel check passes, then for every slot `s`
the upper tail of the packed law times `e^{h (s - τ⁺)}` is at most `cp / 2^100` times the scale,
and the lower tail times `e^{-h (s - τ⁻)}` is at most `cm / 2^100` times the scale, where
`τ⁺ = 496 rows + 16 + 496` and `τ⁻ = 496 rows + 16 - 529` are the slots of the thresholds
`496` and `-529`. -/
theorem hazard_sound (k rows hn cp cm : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (hep : Real.exp h ≤ epN hn / 2 ^ 64) (hem : Real.exp (-h) ≤ emN hn / 2 ^ 64) (hr : rows ≤ 10)
    (hk : rowR k % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024)
    (hok : hazardOk (xNum (rowR k) rows) rows hn cp cm = true) (s : ℕ) :
    (upN (xP k rows) s : ℝ) * Real.exp (h * ((s : ℝ) - (496 * rows + 512 : ℕ))) ≤
        cp / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ) ∧
      (loN (xP k rows) s : ℝ) * Real.exp (-h * ((s : ℝ) - (496 * rows - 513 : ℕ))) ≤
        cm / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ) := by
  have hm := xP_mass k rows hr hk
  have hdeg := xP_deg k rows
  unfold hazardOk at hok
  rw [xNum_eq, Bool.and_eq_true] at hok
  obtain ⟨hu, hl⟩ := hok
  constructor
  · by_cases hs : s < 1024 * rows + 32
    · obtain ⟨t, wd, ht, h1, h2⟩ := chkAll_cover hu hs
      exact okUp_sound (xP k rows) hm _ _ _ _ _ h hh hep hem ht h1 h2
    · rw [upN_eq_zero _ (by omega), Nat.cast_zero, zero_mul]
      positivity
  · by_cases hs : s < 1024 * rows + 32
    · obtain ⟨t, wd, ht, h1, h2⟩ := chkAll_cover hl hs
      exact okLo_sound (xP k rows) hm _ _ _ _ _ h hh hep hem ht h1 h2
    · obtain ⟨t, wd, ht, h1, h2⟩ := chkAll_cover hl (by omega : 1024 * rows + 31 < 1024 * rows + 32)
      have h3 := okLo_sound (xP k rows) hm _ _ _ _ _ h hh hep hem ht h1 h2
      have h4 : ((1024 * rows + 31 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (by omega)
      rw [loN_const _ (by omega : (xP k rows).natDegree ≤ s),
        ← loN_const _ (by omega : (xP k rows).natDegree ≤ 1024 * rows + 31)]
      exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (sub_le_sub_right h4 _) (neg_nonpos.mpr hh))) (Nat.cast_nonneg _)) h3

/-- The row law that the packed law bounds: `2^678 * (rowP k).coeff i ≥ (rowGF cntU 16 k).coeff i`,
so `rowP k / 2^60` dominates the uniform-digit row law `rowGF cntU 16 k / 2^738` coefficientwise. -/
theorem rowGF_le_rowP (k i : ℕ) (hi : i < L) :
    (rowGF cntU 16 k).coeff i ≤ 2 ^ RS * (rowP k).coeff i := by
  rw [coeff_rowP]
  split_ifs
  exact ceil_shift_le _ _

/-! ### Constants and the total (tables generated by `pi3/gen.py`)

`consts` holds, for each coefficient `k`: the grid point `h1` (46 or 47, in thousandths) used for
the positions with a binary row, and the hazard bounds `cp0, cm0` (six field rows, `h = 0.043`),
`cp1, cm1` (five field rows, `h = h1 / 1000`), `cp2, cm2` (five field rows, `h = 0.047`), all over
`2^100`. They are targets taken from the floating-point program; `chk_k` below proves each one for
uniform digits. `psiN` and `binN` are the upper bounds of `hr/params.txt` for `Ψ(h)` and
`Bin_k(h)` over `2^52`. -/

def consts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (46, 3092935619531050956152320, 781234966178435755795584, 955521802865818175502336, 219259855607003257387008, 930074275993469978968832, 206699169673316266897152),
  (46, 3092932177863375676792832, 781234096858326319065856, 955520709491381121746304, 219259604714641900000160, 930073168363482379858688, 206698923514267659222496),
  (46, 3092784739607653651303936, 781196855888939945342208, 955473746227798655878272, 219248828237997475908160, 930025544711863528448768, 206688339661450298466912),
  (46, 3092624529910646936014336, 781156389021012417751168, 955422749520152149681152, 219237126222698898001888, 929973844390821626792576, 206676849811975573277568),
  (46, 3092464922099140862262272, 781116074181467710858112, 955371973812313896872960, 219225474919363490566592, 929922379586162994306816, 206665412303526266430688),
  (46, 3092305914522554838630912, 781075910953390401502336, 955321418395288542126464, 219213874165300186749184, 929871149489739371415680, 206654026956499257236832),
  (46, 3092147505532876666595840, 781035898920514009856896, 955271082561434719845760, 219202323798129540003744, 929820153295145048967808, 206642693591679650155040),
  (46, 3091989693484706563981824, 780996037667231736857088, 955220965604484918408960, 219190823655787180201312, 929769390197733511250432, 206631412030243358486560),
  (46, 3091832476735244280048640, 780956326778594450932608, 955171066819535816482560, 219179373576521397708480, 929718859394608711828736, 206620182093754923334688),
  (46, 3089064458356439055313920, 780257161645349522391680, 954290364875815228117760, 218977282341728147316448, 928826176961585146282240, 206421792865657191755712),
  (46, 3086264855431430995845120, 779550018670042397463424, 953397963135417456407936, 218772506400293816034496, 927921019273022393159424, 206220631143977179941024),
  (46, 3069227632118179595529728, 775246639545415044893952, 947990047611064502418688, 217531573149531622547936, 922422311776013584290560, 204998601567152015577440),
  (46, 3052322407157140619858432, 770976601473081088355456, 942633390783168610760832, 216302402031616778321152, 916972284186349575276288, 203787390584806816135680),
  (46, 3035576949390925707385344, 766746918498427852275072, 937321664822279234304640, 215083541024242968615392, 911572064503483506781952, 202587248882887855418240),
  (47, 2962386794992090949231616, 748260045562792173072256, 887946809578524782352128, 197336785879711302845088, 887946809578524782352128, 197336785879711302845088),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202144314228987463168, 713861589191923783559168, 844135774856885495081984, 187600246838440826224768, 844135774856885495081984, 187600246838440826224768),
  (47, 2826202146954984631634432, 713861589858943712383104, 844135775700997697608704, 187600247026035781377408, 844135775700997697608704, 187600247026035781377408),
  (47, 2826202159732231391036928, 713861593086309367848704, 844135779793775795130368, 187600247935612642504736, 844135779793775795130368, 187600247935612642504736),
  (47, 2826202172561679232737792, 713861596326859645962752, 844135783906869778425472, 187600248849704189654336, 844135783906869778425472, 187600248849704189654336),
  (47, 2826202185443516061735424, 713861599580641925628416, 844135788040363802089728, 187600249768329481761760, 844135788040363802089728, 187600249768329481761760),
  (47, 2826202198377887907057152, 713861602847694861588224, 844135792194331149072512, 187600250691504826296512, 844135792194331149072512, 187600250691504826296512),
  (47, 2826202211364917175387648, 713861606128047713334784, 844135796368837183469696, 187600251619244584569184, 844135796368837183469696, 187600251619244584569184),
  (47, 2826202224404807340996608, 713861609421753496921216, 844135800563972368116224, 187600252551568922812640, 844135800563972368116224, 187600252551568922812640),
  (47, 2826202237497672757497344, 713861612728838519047296, 844135804779799919622272, 187600253488491933901760, 844135804779799919622272, 187600253488491933901760),
  (47, 2826202511033143057087488, 713861681820310952283904, 844135892417058144728320, 187600272964945715008224, 844135892417058144728320, 187600272964945715008224),
  (47, 2826202834152278885418496, 713861763435966403970688, 844135996093755365541632, 187600296005995165198080, 844135996093755365541632, 187600296005995165198080),
  (47, 2826203158543278686476800, 713861845372877662707712, 844136100266105438341632, 187600319157197880896416, 844136100266105438341632, 187600319157197880896416),
  (47, 2826203484209760973660160, 713861927631958617876480, 844136204935869704052608, 187600342418945711133824, 844136204935869704052608, 187600342418945711133824),
  (47, 2826205432680230871805952, 713862419790041372411520, 844136828855367485168384, 187600481078454630568768, 844136828855367485168384, 187600481078454630568768),
  (47, 2826208639756714212281344, 713863229855492157230464, 844137857827868695031680, 187600709756708551964576, 844137857827868695031680, 187600709756708551964576),
  (47, 2826211859437421389632512, 713864043104605384551424, 844138891711762973056896, 187600939526467846641280, 844138891711762973056896, 187600939526467846641280),
  (47, 2826215089141917485403136, 713864858885595523295744, 844139929681589701076352, 187601170204282508829696, 844139929681589701076352, 187601170204282508829696),
  (47, 2826218331471788541540864, 713865677855589840993024, 844140972578016111906816, 187601401976981545932736, 844140972578016111906816, 187601401976981545932736),
  (47, 2826221576448598926911488, 713866497494166249140224, 844142017185490405767808, 187601634129943122990720, 844142017185490405767808, 187601634129943122990720),
  (47, 2826224834578579885226496, 713867320455061406069504, 844143066933153041328256, 187601867425257065233248, 844143066933153041328256, 187601867425257065233248),
  (47, 2826228104977293727559680, 713868146514877609322368, 844144121478383950091264, 187602101786780005891712, 844144121478383950091264, 187602101786780005891712),
  (47, 2826231388261121462062592, 713868975829304082194560, 844145181065962544283264, 187602337268911045983264, 844145181065962544283264, 187602337268911045983264),
  (47, 2826234684344992053502464, 713869808376854156554752, 844146245666120914057728, 187602573865035090702624, 844146245666120914057728, 187602573865035090702624),
  (47, 2826369964839032605544960, 713903978455117975403392, 844189664296406343412480, 187612223196341095265472, 844189664296406343412480, 187612223196341095265472),
  (47, 2826518505197763663063040, 713941497801268817700992, 844237400160626003799424, 187622831987222480474016, 844237400160626003799424, 187622831987222480474016),
  (47, 2826667345444586093423104, 713979092895215805303424, 844285270190324890714496, 187633470594961689224128, 844285270190324890714496, 187633470594961689224128),
  (47, 2826816697211964135544320, 714016817192547753514496, 844333342891345350666624, 187644154244258891155168, 844333342891345350666624, 187644154244258891155168),
  (47, 2826966608386136400035328, 714054682788696524428032, 844381633940499394597248, 187654886419118945705504, 844381633940499394597248, 187654886419118945705504),
  (47, 2827117080485037044971008, 714092690067073811554304, 844430144079360004277632, 187665667284348696455744, 844430144079360004277632, 187665667284348696455744),
  (47, 2827266471227934532832256, 714130424209110208845440, 844478341393886935753088, 187676378627679483225504, 844478341393886935753088, 187676378627679483225504),
  (47, 2829828690943998343036928, 714777607299692558648192, 845301005011283632764288, 187859206914651210547680, 845301005011283632764288, 187859206914651210547680),
  (47, 2832362088057579686819328, 715417510178965824907392, 846112366193273708526208, 188039523354909044967296, 846112366193273708526208, 188039523354909044967296),
  (47, 2848203108549117585459200, 719418744161914452650496, 851202258038860837479808, 189170697977587562482272, 851202258038860837479808, 189170697977587562482272),
  (47, 2864194288007228441695232, 723457906330121069785984, 856358639753097802315904, 190316649270254914241792, 856358639753097802315904, 190316649270254914241792),
  (47, 2880348981596231549275136, 727538370022910046770944, 861561175957335726583040, 191472857910110929283104, 861561175957335726583040, 191472857910110929283104),
  (47, 2950756709941806704322560, 745322438635724193524992, 884188004214160731507072, 196501431147480447997472, 884188004214160731507072, 196501431147480447997472),
  (46, 3092940361542930751943168, 781236163948432948247424, 955523311539972563595008, 219260201796568086388064, 930075805190262681330304, 206699509521127833027328),
  (46, 3092937060973786639195136, 781235330267962970523264, 955522262229557208893568, 219259961015405965665664, 930074741904255633083776, 206699273217060131686304),
  (46, 3092933772785528924681728, 781234499714741522938624, 955521217464755562804352, 219259721277308081389312, 930073683459739651415808, 206699037988962422338816),
  (46, 3092793154984339419638272, 781198981502702974566144, 955476432648413904604160, 219249444680442307538816, 930028271201697789705472, 206688945594975670502720),
  (46, 3092640307498051457057792, 781160374232630404119552, 955427783437337017658368, 219238281336011895278240, 929978952323864284629120, 206677984996063737145632),
  (46, 3092488007924985027757056, 781121905358249410423936, 955379335376506042537216, 219227164148742625335904, 929929847792805940049024, 206667072033455291668224),
  (46, 3092336254830727061092864, 781083574517248286457216, 955331087849894306228992, 219216092977277426178848, 929880956906435727904128, 206656206551118955905344),
  (46, 3092185046783027541389312, 781045381347857162681984, 955283040242611826744448, 219205067680519608914752, 929832278964125031356672, 206645388393347152269440),
  (46, 3092034382351743673309696, 781007325488842638331264, 955235191940887730577664, 219194088117629948053568, 929783813266684317420928, 206634617404752781858624),
  (46, 3091884260108960141055488, 780969406579530598444032, 955187542332106625745024, 219183154148033761499424, 929735559116399644220032, 206623893430276203785184),
  (46, 3089244461997711696476160, 780302628203953409478784, 954347759316216851750656, 218990452419770784289696, 928884399122801688785408, 206434732125123586080192),
  (46, 3086575918514165100306944, 779628589124397568076928, 953497330438494635560960, 218795307827178503246464, 928021888755279304402304, 206243048319428670112576),
  (46, 3070321055478084782486528, 775522823943241557265280, 948337543368326085798016, 217611311643549065407296, 922776361181360604949376, 205077285302416731277632),
  (46, 3054186374330257920033792, 771447415130583478937856, 943225377670564455723776, 216438242950225319900192, 917575145788301339963520, 203921370198874128097248),
  (46, 3038189248478061491050496, 767406750981231415486976, 938154128700775062865920, 215274563258638759595104, 912417893169792187240320, 202775225356944508870624),
  (47, 2968311634126019350311424, 749756582209460070861568, 889862987715658157756672, 197762636201685959573728, 889862987715658157756672, 197762636201685959573728),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057474171776, 188446731042870977459264, 847944658970057474171776, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755026835968, 716847615087106285300352, 847944658970057205736064, 188446731042870977459264, 847944658970057205736064, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106151082496, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106151082496, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106151082496, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023924254899963565056, 716847615733765231151232, 847944659790812951179520, 188446731225275023476640, 847944659790812951179520, 188446731225275023476640),
  (47, 2838023926786829085734400, 716847616373298282591360, 847944660600593970973568, 188446731405240700149600, 847944660600593970973568, 188446731405240700149600),
  (47, 2838023939037000177139200, 716847619467530293897728, 847944664526707448460800, 188446732277777828655712, 847944664526707448460800, 188446732277777828655712),
  (47, 2838023951334863704623616, 716847622573809297305088, 847944668471387147750656, 188446733154441082490976, 847944668471387147750656, 188446733154441082490976),
  (47, 2838023963680573213414912, 716847625692173544902400, 847944672434702191038976, 188446734035245963817760, 847944672434702191038976, 188446734035245963817760),
  (47, 2838023976074239299026432, 716847628822651222439424, 847944676416713110578816, 188446734920205693094880, 847944676416713110578816, 188446734920205693094880),
  (47, 2838023988515980610042880, 716847631965271992062336, 847944680417479096444672, 188446735809333658553472, 847944680417479096444672, 188446735809333658553472),
  (47, 2838024001005988272691200, 716847635120083769545728, 847944684437082289964416, 188446736702647878940704, 847944684437082289964416, 188446736702647878940704),
  (47, 2838024013544340670199296, 716847638287106687568000, 847944688475572620180480, 188446737600159595002016, 847944688475572620180480, 188446737600159595002016),
  (47, 2838024275580472281605632, 716847704473996805808384, 847944772459772992620672, 188446756264759831291008, 847944772459772992620672, 188446756264759831291008),
  (47, 2838024585074627413381120, 716847782648161071717120, 847944871798735133462400, 188446778341793490187616, 847944871798735133462400, 188446778341793490187616),
  (47, 2838024895729709017442816, 716847861115559006482560, 847944971590179892433408, 188446800519386488691360, 847944971590179892433408, 188446800519386488691360),
  (47, 2838025207548856181006848, 716847939876985985119360, 847945071835640037449216, 188446822797879639493088, 847945071835640037449216, 188446822797879639493088),
  (47, 2838027074035669828181504, 716848411327070734406784, 847945669719777423661696, 188446955671304501215840, 847945669719777423661696, 188446955671304501215840),
  (47, 2838030145827588946925568, 716849187221416128433536, 847946655620113334306944, 188447174777225691267712, 847946655620113334306944, 188447174777225691267712),
  (47, 2838033229124239627307520, 716849966021704806516352, 847947646004075242077952, 188447394879585076106400, 847947646004075242077952, 188447394879585076106400),
  (47, 2838036321204733870152704, 716850747040678800414336, 847948639999751205241856, 188447615784609954657760, 847948639999751205241856, 188447615784609954657760),
  (47, 2838039424798967303387648, 716851530967869191977600, 847949638488582230653952, 188447837688190482446656, 847949638488582230653952, 188447837688190482446656),
  (47, 2838042529410535577845760, 716852315152027990359936, 847950638085859607131264, 188448059838112080771008, 847950638085859607131264, 188448059838112080771008),
  (47, 2838045646063244054774272, 716853102377619374548224, 847951642388897693167872, 188448283033838778378784, 847951642388897693167872, 188448283033838778378784),
  (47, 2838048773865573711164416, 716853892419459873509888, 847952651051720436995456, 188448507198481796083616, 847952651051720436995456, 188448507198481796083616),
  (47, 2838051913430757341137408, 716854685432441724911744, 847953664317486838664960, 188448732386080161949472, 847953664317486838664960, 188448732386080161949472),
  (47, 2838055064668843748216320, 716855481393846274922240, 847954682154043937028736, 188448958589488553530944, 847954682154043937028736, 188448958589488553530944),
  (47, 2838184502877456253618176, 716888175787448028692480, 847996230298807024639744, 188458192225173136190752, 847996230298807024639744, 188458192225173136190752),
  (47, 2838326605544869360984576, 716924069057216721834752, 848041900796839162830336, 188468342010265852908352, 848041900796839162830336, 188468342010265852908352),
  (47, 2838468945733855541640192, 716960022321819035470976, 848087681992401758316544, 188478516396713815504896, 848087681992401758316544, 188478516396713815504896),
  (47, 2838611745952739274311168, 716996091783939833731456, 848133645912123984274432, 188488731391673773190208, 848133645912123984274432, 188488731391673773190208),
  (47, 2838755056230148882049536, 717032290080152812234368, 848179808892866236593024, 188498990625839662592000, 848179808892866236593024, 188498990625839662592000),
  (47, 2838898877886230795357184, 717068617543911496783232, 848226171579468809174400, 188509294242520519077504, 848226171579468809174400, 188509294242520519077504),
  (47, 2839041484342561129104896, 717104638064152530238080, 848272174526501930274176, 188519517910887439823552, 848272174526501930274176, 188519517910887439823552),
  (47, 2841491490668447465121280, 717723477524325780817408, 849058808462696484214144, 188694338982327767403904, 849058808462696484214144, 188694338982327767403904),
  (47, 2843915210050848530685440, 718335677247391221345920, 849835134136894080905344, 188866869151578254802080, 849835134136894080905344, 188866869151578254802080),
  (47, 2859074413735824997625344, 722164693248675042522112, 854719000214260743325824, 189952256726575034630048, 854719000214260743325824, 189952256726575034630048),
  (47, 2874401788059447859291136, 726036186947317318387968, 859649675483894917254656, 191048047149413579985312, 859649675483894917254656, 191048047149413579985312),
  (47, 2889843425864329293683200, 729936542102482669782656, 864622413512016393788928, 192153185575393350331616, 864622413512016393788928, 192153185575393350331616),
  (47, 2957179694699355705941504, 746944800332536634469248, 886263940569526089477120, 196962786043561705191744, 886263940569526089477120, 196962786043561705191744),
  (46, 3092939074787282890306048, 781235838930835207403136, 955522901229295474601984, 219260107644179676289216, 930075388937251616235904, 206699417013299034879616)]

def cst (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := consts.getD k (0, 0, 0, 0, 0, 0, 0)

def chkK (k : ℕ) : Bool :=
  chkRow (rowR k) (cst k).1 (cst k).2.1 (cst k).2.2.1 (cst k).2.2.2.1 (cst k).2.2.2.2.1
    (cst k).2.2.2.2.2.1 (cst k).2.2.2.2.2.2

theorem h1_spec : ∀ k < 128, (cst k).1 = 46 ∨ (cst k).1 = 47 := by decide +kernel

theorem exp_43 : Real.exp (((43 : ℕ) : ℝ) / 1000) ≤ epN 43 / 2 ^ 64 ∧
    Real.exp (-(((43 : ℕ) : ℝ) / 1000)) ≤ emN 43 / 2 ^ 64 := by
  have hu := Real.exp_bound' (x := ((43 : ℕ) : ℝ) / 1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  have hl := Real.sum_le_exp_of_nonneg (x := ((43 : ℕ) : ℝ) / 1000) (by norm_num) 10
  rw [Real.exp_neg]
  norm_num [sum_range_succ, Nat.factorial, epN, emN] at hu hl ⊢
  exact ⟨hu.trans (by norm_num), (inv_anti₀ (by norm_num) hl).trans (by norm_num)⟩

theorem exp_46 : Real.exp (((46 : ℕ) : ℝ) / 1000) ≤ epN 46 / 2 ^ 64 ∧
    Real.exp (-(((46 : ℕ) : ℝ) / 1000)) ≤ emN 46 / 2 ^ 64 := by
  have hu := Real.exp_bound' (x := ((46 : ℕ) : ℝ) / 1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  have hl := Real.sum_le_exp_of_nonneg (x := ((46 : ℕ) : ℝ) / 1000) (by norm_num) 10
  rw [Real.exp_neg]
  norm_num [sum_range_succ, Nat.factorial, epN, emN] at hu hl ⊢
  exact ⟨hu.trans (by norm_num), (inv_anti₀ (by norm_num) hl).trans (by norm_num)⟩

theorem exp_47 : Real.exp (((47 : ℕ) : ℝ) / 1000) ≤ epN 47 / 2 ^ 64 ∧
    Real.exp (-(((47 : ℕ) : ℝ) / 1000)) ≤ emN 47 / 2 ^ 64 := by
  have hu := Real.exp_bound' (x := ((47 : ℕ) : ℝ) / 1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  have hl := Real.sum_le_exp_of_nonneg (x := ((47 : ℕ) : ℝ) / 1000) (by norm_num) 10
  rw [Real.exp_neg]
  norm_num [sum_range_succ, Nat.factorial, epN, emN] at hu hl ⊢
  exact ⟨hu.trans (by norm_num), (inv_anti₀ (by norm_num) hl).trans (by norm_num)⟩

theorem exp_bounds (hn : ℕ) (h : hn = 43 ∨ hn = 46 ∨ hn = 47) :
    Real.exp ((hn : ℝ) / 1000) ≤ epN hn / 2 ^ 64 ∧ Real.exp (-((hn : ℝ) / 1000)) ≤ emN hn / 2 ^ 64 := by
  rcases h with rfl | rfl | rfl
  · exact exp_43
  · exact exp_46
  · exact exp_47

/-- The three hazard statements of coefficient `k`, for every slot `s`, from its kernel check. -/
theorem coeff_sound (k : ℕ) (hk : k < 128) (hc : chkK k = true) (s : ℕ) :
    ((upN (xP k 10) s : ℝ) * Real.exp (((43 : ℕ) : ℝ) / 1000 * ((s : ℝ) - (496 * 10 + 512 : ℕ))) ≤
        (cst k).2.1 / 2 ^ 100 * (2 ^ (60 * 10) * 32 : ℕ) ∧
      (loN (xP k 10) s : ℝ) * Real.exp (-(((43 : ℕ) : ℝ) / 1000) * ((s : ℝ) - (496 * 10 - 513 : ℕ))) ≤
        (cst k).2.2.1 / 2 ^ 100 * (2 ^ (60 * 10) * 32 : ℕ)) ∧
    ((upN (xP k 9) s : ℝ) *
          Real.exp ((((cst k).1 : ℕ) : ℝ) / 1000 * ((s : ℝ) - (496 * 9 + 512 : ℕ))) ≤
        (cst k).2.2.2.1 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ) ∧
      (loN (xP k 9) s : ℝ) *
          Real.exp (-((((cst k).1 : ℕ) : ℝ) / 1000) * ((s : ℝ) - (496 * 9 - 513 : ℕ))) ≤
        (cst k).2.2.2.2.1 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ)) ∧
    ((upN (xP k 9) s : ℝ) * Real.exp (((47 : ℕ) : ℝ) / 1000 * ((s : ℝ) - (496 * 9 + 512 : ℕ))) ≤
        (cst k).2.2.2.2.2.1 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ) ∧
      (loN (xP k 9) s : ℝ) * Real.exp (-(((47 : ℕ) : ℝ) / 1000) * ((s : ℝ) - (496 * 9 - 513 : ℕ))) ≤
        (cst k).2.2.2.2.2.2 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ)) := by
  unfold chkK chkRow at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hm, c0⟩, c1⟩, c2⟩ := hc
  have b43 := exp_bounds 43 (Or.inl rfl)
  have b47 := exp_bounds 47 (Or.inr (Or.inr rfl))
  have b1 := exp_bounds (cst k).1 (Or.inr (h1_spec k hk))
  exact ⟨hazard_sound k 10 43 _ _ _ (by positivity) b43.1 b43.2 (by decide) hm c0 s,
    hazard_sound k 9 (cst k).1 _ _ _ (by positivity) b1.1 b1.2 (by decide) hm c1 s,
    hazard_sound k 9 47 _ _ _ (by positivity) b47.1 b47.2 (by decide) hm c2 s⟩

def psiN : ℕ → ℕ
  | 43 => 6490547275211954 | 46 => 7034040918126361 | _ => 7254530164122609

def binN (hn k : ℕ) : ℕ :=
  if hn = 46 then [4831190844449894, 4831190754084298, 4831186927252879, 4831182755325077, 4831178586531525, 4831174420869957, 4831170258338104, 4831166098933705, 4831161942654494, 4831089574117059, 4831016998557133, 4830572349617975, 4830128033861944, 4829684051048024, 4827736094752134, 4823975055095370, 4823975055095435, 4823975055095501, 4823975055096135, 4823975055096770, 4823975055097406, 4823975055100185, 4823975055105321, 4823975055110462, 4823975055115607, 4823975055120757, 4823975055125910, 4823975055187813, 4823975055249656, 4823975055617404, 4823975055985456, 4823975056353809, 4823975056722466, 4823975057091426, 4823975057460689, 4823975057830256, 4823975065585818, 4823975074714388, 4823975083850209, 4823975092993287, 4823975148460073, 4823975239041085, 4823975329693942, 4823975420418699, 4823975511215411, 4823975602084133, 4823975693024920, 4823975784037826, 4823975875122907, 4823975966280218, 4823979790253695, 4823983967778634, 4823988148445256, 4823992332255838, 4823996519212655, 4824000709317986, 4824004902574112, 4824077343533865, 4824149648554087, 4824594498094628, 4825039681236899, 4825485198222403, 4827428070994571, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817498, 4831191663817497, 4831191663817494, 4831191663817491, 4831191663817482, 4831191663817460, 4831191663817438, 4831191663817372, 4831191663817306, 4831191663816667, 4831191663816028, 4831191663815389, 4831191663812583, 4831191663807408, 4831191663802237, 4831191663797070, 4831191663791907, 4831191663786749, 4831191663724395, 4831191663661896, 4831191663290971, 4831191662920351, 4831191662550035, 4831191662180024, 4831191661810316, 4831191661440911, 4831191661071810, 4831191653268646, 4831191644104565, 4831191634947752, 4831191625798201, 4831191569958543, 4831191479018240, 4831191388149967, 4831191297353670, 4831191206629293, 4831191115976782, 4831191025396081, 4831190934887137].getD k 0
  else [4846114107979234, 4846114013380036, 4846110006296445, 4846105638081527, 4846101273292284, 4846096911926127, 4846092553980471, 4846088199452734, 4846083848340334, 4846008072849345, 4845932071069288, 4845466491786751, 4845001276675833, 4844536425461544, 4842496616261235, 4838558570091494, 4838558570091563, 4838558570091631, 4838558570092295, 4838558570092960, 4838558570093625, 4838558570096534, 4838558570101912, 4838558570107294, 4838558570112680, 4838558570118072, 4838558570123468, 4838558570188273, 4838558570253012, 4838558570637983, 4838558571023284, 4838558571408915, 4838558571794878, 4838558572181172, 4838558572567798, 4838558572954756, 4838558581074178, 4838558590631422, 4838558600196590, 4838558609769690, 4838558667838477, 4838558762673062, 4838558857586170, 4838558952577864, 4838559047648206, 4838559142797259, 4838559238025085, 4838559333331747, 4838559428717308, 4838559524181831, 4838563528140926, 4838567902472873, 4838572280238975, 4838576661441828, 4838581046084031, 4838585434168183, 4838589825696886, 4838665680343793, 4838741386410727, 4839207184933520, 4839673348105540, 4840139876202362, 4842174128987549, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883976, 4846114965883975, 4846114965883972, 4846114965883968, 4846114965883959, 4846114965883936, 4846114965883914, 4846114965883844, 4846114965883775, 4846114965883106, 4846114965882437, 4846114965881768, 4846114965878829, 4846114965873410, 4846114965867995, 4846114965862584, 4846114965857178, 4846114965851777, 4846114965786479, 4846114965721022, 4846114965332580, 4846114964944471, 4846114964556695, 4846114964169251, 4846114963782139, 4846114963395358, 4846114963008909, 4846114954837455, 4846114945241394, 4846114935653278, 4846114926073099, 4846114867596742, 4846114772369423, 4846114677220837, 4846114582150923, 4846114487159618, 4846114392246859, 4846114297412583, 4846114202656729].getD k 0

/-- The field modulus of the fp32 schedule. -/
def Q : ℕ := 2 ^ 32 - 99

/-- `(2^32 / Q)^372 ≤ r6 / 10^8` and `(2^32 / Q)^310 ≤ r5 / 10^8`: the cost of replacing the exact
field-digit laws of six or five rows (at most 62 digits per row, each at most `2^28 / Q`) by
uniform digits. -/
def r6 : ℕ := 100000858
def r5 : ℕ := 100000715

theorem r6_spec : 2 ^ (32 * 372) * 10 ^ 8 ≤ r6 * Q ^ 372 := by decide +kernel
theorem r5_spec : 2 ^ (32 * 310) * 10 ^ 8 ≤ r5 * Q ^ 310 := by decide +kernel

def chooseK (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- The number of supports in colex cylinders `8..29`, out of `2^98`. -/
def lateW : ℕ := 2 ^ 98 - (chooseK 126 31 + chooseK 122 30 + chooseK 121 29 + chooseK 114 28 +
  chooseK 104 27 + chooseK 100 26 + chooseK 92 25 + chooseK 91 24)

/-- The contribution of coefficient `k`, over `2^204 * 10^8`: 80 positions with six field rows,
192 with five field rows and the binary row, 240 with five field rows. -/
def term (k : ℕ) : ℕ :=
  match cst k with
  | (h1, cp0, cm0, cp1, cm1, cp2, cm2) =>
    80 * psiN 43 * r6 * (cp0 + cm0) * 2 ^ 52 + 192 * psiN h1 * binN h1 k * r5 * (cp1 + cm1) +
      240 * psiN 47 * r5 * (cp2 + cm2) * 2 ^ 52

/-- **The total.** `∑_k term k / (2^204 10^8) + 12 lateW / 2^98 ≤ 0.119194`. -/
theorem total_le : ksum term 128 * 10 ^ 6 + 12 * lateW * 2 ^ 106 * 10 ^ 14 ≤ 119194 * 2 ^ 204 * 10 ^ 8 := by
  decide +kernel

/-! ### The checked coefficients (generated by `pi3/gen.py`) -/

theorem chk_0 : chkK 0 = true := by decide +kernel

theorem chk_1 : chkK 1 = true := by decide +kernel

theorem chk_2 : chkK 2 = true := by decide +kernel

theorem chk_3 : chkK 3 = true := by decide +kernel

theorem chk_4 : chkK 4 = true := by decide +kernel

theorem chk_5 : chkK 5 = true := by decide +kernel

theorem chk_6 : chkK 6 = true := by decide +kernel

theorem chk_7 : chkK 7 = true := by decide +kernel

theorem chk_8 : chkK 8 = true := by decide +kernel

theorem chk_9 : chkK 9 = true := by decide +kernel

theorem chk_10 : chkK 10 = true := by decide +kernel

theorem chk_11 : chkK 11 = true := by decide +kernel

theorem chk_12 : chkK 12 = true := by decide +kernel

theorem chk_13 : chkK 13 = true := by decide +kernel

theorem chk_14 : chkK 14 = true := by decide +kernel

theorem chk_15 : chkK 15 = true := by decide +kernel

theorem chk_16 : chkK 16 = true := by decide +kernel

theorem chk_17 : chkK 17 = true := by decide +kernel

theorem chk_18 : chkK 18 = true := by decide +kernel

theorem chk_19 : chkK 19 = true := by decide +kernel

theorem chk_20 : chkK 20 = true := by decide +kernel

theorem chk_21 : chkK 21 = true := by decide +kernel

theorem chk_22 : chkK 22 = true := by decide +kernel

theorem chk_23 : chkK 23 = true := by decide +kernel

theorem chk_24 : chkK 24 = true := by decide +kernel

theorem chk_25 : chkK 25 = true := by decide +kernel

theorem chk_26 : chkK 26 = true := by decide +kernel

theorem chk_27 : chkK 27 = true := by decide +kernel

theorem chk_28 : chkK 28 = true := by decide +kernel

theorem chk_29 : chkK 29 = true := by decide +kernel

theorem chk_30 : chkK 30 = true := by decide +kernel

theorem chk_31 : chkK 31 = true := by decide +kernel

theorem chk_32 : chkK 32 = true := by decide +kernel

theorem chk_33 : chkK 33 = true := by decide +kernel

theorem chk_34 : chkK 34 = true := by decide +kernel

theorem chk_35 : chkK 35 = true := by decide +kernel

theorem chk_36 : chkK 36 = true := by decide +kernel

theorem chk_37 : chkK 37 = true := by decide +kernel

theorem chk_38 : chkK 38 = true := by decide +kernel

theorem chk_39 : chkK 39 = true := by decide +kernel

theorem chk_40 : chkK 40 = true := by decide +kernel

theorem chk_41 : chkK 41 = true := by decide +kernel

theorem chk_42 : chkK 42 = true := by decide +kernel

theorem chk_43 : chkK 43 = true := by decide +kernel

theorem chk_44 : chkK 44 = true := by decide +kernel

theorem chk_45 : chkK 45 = true := by decide +kernel

theorem chk_46 : chkK 46 = true := by decide +kernel

theorem chk_47 : chkK 47 = true := by decide +kernel

theorem chk_48 : chkK 48 = true := by decide +kernel

theorem chk_49 : chkK 49 = true := by decide +kernel

theorem chk_50 : chkK 50 = true := by decide +kernel

theorem chk_51 : chkK 51 = true := by decide +kernel

theorem chk_52 : chkK 52 = true := by decide +kernel

theorem chk_53 : chkK 53 = true := by decide +kernel

theorem chk_54 : chkK 54 = true := by decide +kernel

theorem chk_55 : chkK 55 = true := by decide +kernel

theorem chk_56 : chkK 56 = true := by decide +kernel

theorem chk_57 : chkK 57 = true := by decide +kernel

theorem chk_58 : chkK 58 = true := by decide +kernel

theorem chk_59 : chkK 59 = true := by decide +kernel

theorem chk_60 : chkK 60 = true := by decide +kernel

theorem chk_61 : chkK 61 = true := by decide +kernel

theorem chk_62 : chkK 62 = true := by decide +kernel

theorem chk_63 : chkK 63 = true := by decide +kernel

theorem chk_64 : chkK 64 = true := by decide +kernel

theorem chk_65 : chkK 65 = true := by decide +kernel

theorem chk_66 : chkK 66 = true := by decide +kernel

theorem chk_67 : chkK 67 = true := by decide +kernel

theorem chk_68 : chkK 68 = true := by decide +kernel

theorem chk_69 : chkK 69 = true := by decide +kernel

theorem chk_70 : chkK 70 = true := by decide +kernel

theorem chk_71 : chkK 71 = true := by decide +kernel

theorem chk_72 : chkK 72 = true := by decide +kernel

theorem chk_73 : chkK 73 = true := by decide +kernel

theorem chk_74 : chkK 74 = true := by decide +kernel

theorem chk_75 : chkK 75 = true := by decide +kernel

theorem chk_76 : chkK 76 = true := by decide +kernel

theorem chk_77 : chkK 77 = true := by decide +kernel

theorem chk_78 : chkK 78 = true := by decide +kernel

theorem chk_79 : chkK 79 = true := by decide +kernel

theorem chk_80 : chkK 80 = true := by decide +kernel

theorem chk_81 : chkK 81 = true := by decide +kernel

theorem chk_82 : chkK 82 = true := by decide +kernel

theorem chk_83 : chkK 83 = true := by decide +kernel

theorem chk_84 : chkK 84 = true := by decide +kernel

theorem chk_85 : chkK 85 = true := by decide +kernel

theorem chk_86 : chkK 86 = true := by decide +kernel

theorem chk_87 : chkK 87 = true := by decide +kernel

theorem chk_88 : chkK 88 = true := by decide +kernel

theorem chk_89 : chkK 89 = true := by decide +kernel

theorem chk_90 : chkK 90 = true := by decide +kernel

theorem chk_91 : chkK 91 = true := by decide +kernel

theorem chk_92 : chkK 92 = true := by decide +kernel

theorem chk_93 : chkK 93 = true := by decide +kernel

theorem chk_94 : chkK 94 = true := by decide +kernel

theorem chk_95 : chkK 95 = true := by decide +kernel

theorem chk_96 : chkK 96 = true := by decide +kernel

theorem chk_97 : chkK 97 = true := by decide +kernel

theorem chk_98 : chkK 98 = true := by decide +kernel

theorem chk_99 : chkK 99 = true := by decide +kernel

theorem chk_100 : chkK 100 = true := by decide +kernel

theorem chk_101 : chkK 101 = true := by decide +kernel

theorem chk_102 : chkK 102 = true := by decide +kernel

theorem chk_103 : chkK 103 = true := by decide +kernel

theorem chk_104 : chkK 104 = true := by decide +kernel

theorem chk_105 : chkK 105 = true := by decide +kernel

theorem chk_106 : chkK 106 = true := by decide +kernel

theorem chk_107 : chkK 107 = true := by decide +kernel

theorem chk_108 : chkK 108 = true := by decide +kernel

theorem chk_109 : chkK 109 = true := by decide +kernel

theorem chk_110 : chkK 110 = true := by decide +kernel

theorem chk_111 : chkK 111 = true := by decide +kernel

theorem chk_112 : chkK 112 = true := by decide +kernel

theorem chk_113 : chkK 113 = true := by decide +kernel

theorem chk_114 : chkK 114 = true := by decide +kernel

theorem chk_115 : chkK 115 = true := by decide +kernel

theorem chk_116 : chkK 116 = true := by decide +kernel

theorem chk_117 : chkK 117 = true := by decide +kernel

theorem chk_118 : chkK 118 = true := by decide +kernel

theorem chk_119 : chkK 119 = true := by decide +kernel

theorem chk_120 : chkK 120 = true := by decide +kernel

theorem chk_121 : chkK 121 = true := by decide +kernel

theorem chk_122 : chkK 122 = true := by decide +kernel

theorem chk_123 : chkK 123 = true := by decide +kernel

theorem chk_124 : chkK 124 = true := by decide +kernel

theorem chk_125 : chkK 125 = true := by decide +kernel

theorem chk_126 : chkK 126 = true := by decide +kernel

theorem chk_127 : chkK 127 = true := by decide +kernel

/-- Every coefficient passes the kernel check. -/
theorem chk_all : ∀ k < 128, chkK k = true
  | 0, _ => chk_0
  | 1, _ => chk_1
  | 2, _ => chk_2
  | 3, _ => chk_3
  | 4, _ => chk_4
  | 5, _ => chk_5
  | 6, _ => chk_6
  | 7, _ => chk_7
  | 8, _ => chk_8
  | 9, _ => chk_9
  | 10, _ => chk_10
  | 11, _ => chk_11
  | 12, _ => chk_12
  | 13, _ => chk_13
  | 14, _ => chk_14
  | 15, _ => chk_15
  | 16, _ => chk_16
  | 17, _ => chk_17
  | 18, _ => chk_18
  | 19, _ => chk_19
  | 20, _ => chk_20
  | 21, _ => chk_21
  | 22, _ => chk_22
  | 23, _ => chk_23
  | 24, _ => chk_24
  | 25, _ => chk_25
  | 26, _ => chk_26
  | 27, _ => chk_27
  | 28, _ => chk_28
  | 29, _ => chk_29
  | 30, _ => chk_30
  | 31, _ => chk_31
  | 32, _ => chk_32
  | 33, _ => chk_33
  | 34, _ => chk_34
  | 35, _ => chk_35
  | 36, _ => chk_36
  | 37, _ => chk_37
  | 38, _ => chk_38
  | 39, _ => chk_39
  | 40, _ => chk_40
  | 41, _ => chk_41
  | 42, _ => chk_42
  | 43, _ => chk_43
  | 44, _ => chk_44
  | 45, _ => chk_45
  | 46, _ => chk_46
  | 47, _ => chk_47
  | 48, _ => chk_48
  | 49, _ => chk_49
  | 50, _ => chk_50
  | 51, _ => chk_51
  | 52, _ => chk_52
  | 53, _ => chk_53
  | 54, _ => chk_54
  | 55, _ => chk_55
  | 56, _ => chk_56
  | 57, _ => chk_57
  | 58, _ => chk_58
  | 59, _ => chk_59
  | 60, _ => chk_60
  | 61, _ => chk_61
  | 62, _ => chk_62
  | 63, _ => chk_63
  | 64, _ => chk_64
  | 65, _ => chk_65
  | 66, _ => chk_66
  | 67, _ => chk_67
  | 68, _ => chk_68
  | 69, _ => chk_69
  | 70, _ => chk_70
  | 71, _ => chk_71
  | 72, _ => chk_72
  | 73, _ => chk_73
  | 74, _ => chk_74
  | 75, _ => chk_75
  | 76, _ => chk_76
  | 77, _ => chk_77
  | 78, _ => chk_78
  | 79, _ => chk_79
  | 80, _ => chk_80
  | 81, _ => chk_81
  | 82, _ => chk_82
  | 83, _ => chk_83
  | 84, _ => chk_84
  | 85, _ => chk_85
  | 86, _ => chk_86
  | 87, _ => chk_87
  | 88, _ => chk_88
  | 89, _ => chk_89
  | 90, _ => chk_90
  | 91, _ => chk_91
  | 92, _ => chk_92
  | 93, _ => chk_93
  | 94, _ => chk_94
  | 95, _ => chk_95
  | 96, _ => chk_96
  | 97, _ => chk_97
  | 98, _ => chk_98
  | 99, _ => chk_99
  | 100, _ => chk_100
  | 101, _ => chk_101
  | 102, _ => chk_102
  | 103, _ => chk_103
  | 104, _ => chk_104
  | 105, _ => chk_105
  | 106, _ => chk_106
  | 107, _ => chk_107
  | 108, _ => chk_108
  | 109, _ => chk_109
  | 110, _ => chk_110
  | 111, _ => chk_111
  | 112, _ => chk_112
  | 113, _ => chk_113
  | 114, _ => chk_114
  | 115, _ => chk_115
  | 116, _ => chk_116
  | 117, _ => chk_117
  | 118, _ => chk_118
  | 119, _ => chk_119
  | 120, _ => chk_120
  | 121, _ => chk_121
  | 122, _ => chk_122
  | 123, _ => chk_123
  | 124, _ => chk_124
  | 125, _ => chk_125
  | 126, _ => chk_126
  | 127, _ => chk_127
  | n + 128, h => absurd h (by omega)

end Pi3

#print axioms Pi3.chain_eq
#print axioms Pi3.slice_eq
#print axioms Pi3.rowR_eq
#print axioms Pi3.hazard_sound
#print axioms Pi3.rowGF_le_rowP
#print axioms Pi3.exp_bounds
#print axioms Pi3.h1_spec
#print axioms Pi3.coeff_sound
#print axioms Pi3.r6_spec
#print axioms Pi3.r5_spec
#print axioms Pi3.total_le
#print axioms Pi3.chk_all
