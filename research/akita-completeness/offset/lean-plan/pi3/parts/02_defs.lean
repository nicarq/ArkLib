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

