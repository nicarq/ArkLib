namespace EarlyRows

/-- The support of colex rank `2^98` among the supports of 31 of 128 positions, largest position
first. The supports of smaller rank are those below it in the colex order (`astarL_count`). -/
def astarL : List (Fin 128) :=
  [126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41,
    36, 34, 25, 20, 17, 8, 4, 0]

/-- The number of free positions of the cylinder at `m`: the positions of `astarL` up to `m`. -/
def kkL (m : Fin 128) : ℕ := (astarL.filter (· ≤ m)).length

/-- The binomial coefficient by a quotient of factorials, which the kernel evaluates quickly. -/
def chooseN (a k : ℕ) : ℕ := a.descFactorial k / k.factorial

theorem chooseN_eq (a k : ℕ) : chooseN a k = a.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial a k).symm

theorem astarL_nodup : astarL.Nodup := by decide

theorem astarL_length : astarL.length = 31 := by decide

/-- The cylinders hold exactly `2^98` supports. -/
theorem astarL_count : (astarL.map fun m => chooseN m.val (kkL m)).sum = 2 ^ 98 := by
  decide +kernel

/-- `min(1, 56/a)`: the largest share of the cell energy `56·256` that `a` free positions can
carry, per position, in units of 256. -/
def pfree (a : ℕ) : ℚ := if a ≤ 56 then 1 else 56 / a

theorem pfree_nonneg (a : ℕ) : 0 ≤ pfree a := by
  unfold pfree
  split_ifs <;> positivity

/-- The L2 row bound of `carry/argument.md` at `c = cosh (16 θ)`, on the colex cylinders. -/
def rowQ (c : ℚ) : ℚ :=
  (astarL.map fun m => (chooseN m.val (kkL m) : ℚ) * c ^ (31 - kkL m) *
    (1 + pfree m.val * (c - 1)) ^ kkL m).sum / 2 ^ 98

/-- A rational upper bound of `cosh x` for `0 ≤ x ≤ 64`. -/
def coshU (x : ℚ) : ℚ := cei ((expHi x + 1 / expLo x) / 2)

theorem cosh_le_coshU {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 64) :
    Real.cosh (x : ℝ) ≤ ((coshU x : ℚ) : ℝ) := by
  have a := expHi_spec h0 h1
  have b := exp_neg_le h0
  have c : (((expHi x + 1 / expLo x) / 2 : ℚ) : ℝ) ≤ ((coshU x : ℚ) : ℝ) := by
    exact_mod_cast le_cei _
  rw [Real.cosh_eq]
  push_cast at b c ⊢
  linarith

/-- A rational upper bound of `(1/256) Σ_{j<256} exp (-θ (n0 + j))`. -/
def tailQ (θ : ℚ) (n0 : ℕ) : ℚ :=
  1 / expLo (θ * n0) * ((1 - 1 / expHi (256 * θ)) / (1 - 1 / expLo θ)) / 256

/-- The decidable conditions under which `ρ_2 ≤ ρ` with Chernoff parameters `θu` and `θd`. -/
def Cert2 (θu θd ρ : ℚ) : Prop :=
  1 < expLo θu ∧ 1 < expLo θd ∧
    131072 * (rowQ (coshU (16 * θu)) ^ 30 * tailQ θu 1793 +
      rowQ (coshU (16 * θd)) ^ 30 * tailQ θd 2049) ≤ ρ

instance (θu θd ρ : ℚ) : Decidable (Cert2 θu θd ρ) := by unfold Cert2; infer_instance

/-- The arithmetic of ρ_2 at `θ = 7/400` and `θ' = 39/2000` (completeness.md Lemma 7.2). -/
theorem cert2 : Cert2 (7 / 400) (39 / 2000) (1712285877 / (2 * 10 ^ 11)) := by decide +kernel

end EarlyRows
