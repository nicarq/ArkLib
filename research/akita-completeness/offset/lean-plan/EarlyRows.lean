import Mathlib

/-! The early rows of the abort bound of `offset/completeness-final.md` Theorem 8.1, as the
predicates of `offset/lean-plan/Model.lean`:

* `EarlyRows.row0 : AkitaOffset.C1.Row0 0.003279282600` (ρ_0, `carry/argument.md` line 37, L15, L17),
* `EarlyRows.row1 : AkitaOffset.C1.Row1 0.000000001500` (ρ_1, the same argument, L16, L17),
* `EarlyRows.row2 : AkitaOffset.C1.Row2 0.008561429385` (ρ_2, completeness.md Lemma 7.2 with the row
  bound of `carry/argument.md` lines 39 to 45).

ρ_0 and ρ_1 are Hoeffding's bound per coordinate with a union over the coordinates and both
tails. ρ_2 is Chernoff's bound for `y_2 = z_2 + u`: the signs are integrated, the support law of
the first `2^98` colex ranks is split into cylinders (`sum_below`, `sum_colexSet`, `astar_below`),
Maclaurin's inequality averages over the free positions of a cylinder, and the chord of
`x ↦ cosh (θ √x)` bounds each entry (`cosh_chord`, `cyl_le`, `mask31_row`).

`lean-check.sh` checks single files, so two blocks are restated with identical text:
the declarations of `Model.lean` that the three predicates read (`earlyrows/extract_model.py`
copies them by name) and `esym` to `esym_le` and `cyl_sum_le` of `TopRows.lean` (lines 27 to 222
and 647 to 660). `earlyrows/build.sh` assembles this file.

The numbers are checked by the kernel on rationals (`cert0`, `cert1`, `cert2`): Taylor
polynomials of `exp` of degree 15 with the remainder of `Real.exp_bound'`, six squarings, and
outward rounding to multiples of `2^-100`. -/

namespace TopRows

open Finset

section Maclaurin

variable {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric sum of degree `k` of `x` over `s`. -/
def esym (x : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

omit [DecidableEq ι] in
theorem esym_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) : 0 ≤ esym x s k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hx i

omit [DecidableEq ι] in
theorem esym_zero (x : ι → ℝ) (s : Finset ι) : esym x s 0 = 1 := by simp [esym]

omit [DecidableEq ι] in
theorem esym_one (x : ι → ℝ) (s : Finset ι) : esym x s 1 = ∑ i ∈ s, x i := by
  simp [esym, powersetCard_one, sum_map]

theorem esym_erase_succ (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ) :
    esym x s (k + 1) = x i * esym x (s.erase i) k + esym x (s.erase i) (k + 1) := by
  have hs : s = insert i (s.erase i) := (insert_erase hi).symm
  have hni : i ∉ s.erase i := notMem_erase i s
  conv_lhs => rw [hs]
  unfold esym
  rw [powersetCard_succ_insert hni, sum_union, add_comm]
  · congr 1
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun t ht => ?_
      rw [prod_insert]
      exact fun h => hni (mem_powersetCard.mp ht |>.1 h)
    · intro t ht t' ht' h
      have h1 : i ∉ t := fun h => hni (mem_powersetCard.mp ht |>.1 h)
      have h2 : i ∉ t' := fun h => hni (mem_powersetCard.mp ht' |>.1 h)
      rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨t', _, rfl⟩ := mem_image.mp ht'
    exact hni (mem_powersetCard.mp ht |>.1 (mem_insert_self i t'))

theorem sum_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, esym x (s.erase i) k = ((#s : ℝ) - k) * esym x s k := by
  unfold esym
  rw [sum_comm' (s' := fun t => s \ t) (t' := s.powersetCard k), mul_sum]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨hts, hk⟩ := mem_powersetCard.mp ht
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hts, hk, Nat.cast_sub]
    exact hk ▸ card_le_card hts
  · intro i t
    simp only [mem_powersetCard, mem_sdiff, subset_erase]
    tauto

theorem sum_mul_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, x i * esym x (s.erase i) k = (k + 1 : ℝ) * esym x s (k + 1) := by
  unfold esym
  have hR : (k + 1 : ℝ) * ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, x i =
      ∑ t ∈ s.powersetCard (k + 1), ∑ _i ∈ t, ∏ i ∈ t, x i := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
    push_cast
    ring
  rw [hR]
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨hi, ⟨hts, hit⟩, hk⟩ := h
    exact ⟨⟨insert_subset hi hts, by rw [card_insert_of_notMem hit, hk]⟩, mem_insert_self _ _⟩
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨⟨hts, hk⟩, hi⟩ := h
    exact ⟨hts hi, ⟨(erase_subset _ _).trans hts, notMem_erase _ _⟩, by
      rw [card_erase_of_mem hi, hk]; rfl⟩
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [erase_insert h.2.1.2]
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [prod_insert h.2.1.2]

/-- The step of Maclaurin's inequality: `n (k+2) e_{k+2} ≤ (n-k-1) e_1 e_{k+1}`. -/
theorem esym_step {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
      ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) * esym x s (k + 1) := by
  set R : ℝ := ∑ i ∈ s, x i ^ 2 * esym x (s.erase i) k with hRdef
  have h1 : (∑ i ∈ s, x i) * esym x s (k + 1) = R + (k + 2) * esym x s (k + 2) := by
    rw [sum_mul, hRdef]
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [esym_erase_succ x hi k]
    ring
  have h2 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k := by
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← sum_mul_esym_erase x (s.erase i) k, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hsym : ∑ i ∈ s, ∑ j ∈ s.erase i, x j ^ 2 * esym x ((s.erase i).erase j) k =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    rw [sum_comm' (s' := fun j => s.erase j) (t' := s)]
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [erase_right_comm]
    · intro i j
      simp only [mem_erase]
      tauto
  have h3 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    have hle : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (x i ^ 2 * esym x ((s.erase i).erase j) k +
            x j ^ 2 * esym x ((s.erase i).erase j) k) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have he := esym_nonneg hx ((s.erase i).erase j) k
      nlinarith [mul_nonneg (sq_nonneg (x i - x j)) he]
    refine hle.trans (le_of_eq ?_)
    simp_rw [← sum_div, sum_add_distrib]
    rw [hsym]
    ring
  have h4 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k =
      ((#s : ℝ) - (k + 1)) * R := by
    rw [hRdef, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, sum_esym_erase, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    push_cast
    ring
  have hR : R = (∑ i ∈ s, x i) * esym x s (k + 1) - (k + 2) * esym x s (k + 2) := by linarith
  have h5 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) ≤ ((#s : ℝ) - (k + 1)) * R := by
    rw [h2, ← h4]
    exact h3
  rw [hR] at h5
  nlinarith [h5]

/-- **Maclaurin's inequality** for nonnegative reals: the mean of the products over the
`k`-subsets of `s` is at most the `k`-th power of the mean. -/
theorem esym_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    esym x s k ≤ (#s).choose k * ((∑ i ∈ s, x i) / #s) ^ k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases k with _ | k
    · simp [esym]
    · simp [esym, powersetCard_eq_empty.mpr (show #(∅ : Finset ι) < k + 1 by simp)]
  have hn : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  induction k with
  | zero => simp [esym_zero]
  | succ k ih =>
    rcases k with _ | k
    · rw [esym_one]
      simp [mul_div_cancel₀ _ hn.ne']
    · have hstep := esym_step hx s k
      rcases le_or_gt (#s) (k + 1) with hle | hlt
      · have h0 : esym x s (k + 1 + 1) = 0 := by
          unfold esym
          rw [powersetCard_eq_empty.mpr (by omega), sum_empty]
        rw [h0]
        positivity
      · have hc : ((#s).choose (k + 2) : ℝ) * (k + 2) = (#s).choose (k + 1) * ((#s : ℝ) - (k + 1)) := by
          have h := Nat.choose_succ_right_eq (#s) (k + 1)
          have h' : (((#s).choose (k + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ) =
              (((#s).choose (k + 1) * (#s - (k + 1)) : ℕ) : ℝ) := by rw [h]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le] at h'
          push_cast at h'
          linarith
        have hpos : (0 : ℝ) < (#s : ℝ) - (k + 1) := by
          have : ((k + 1 : ℕ) : ℝ) < #s := by exact_mod_cast hlt
          push_cast at this
          linarith
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have e1 : (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
            ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hpos.le hS))
        have e2 : ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) =
            (#s : ℝ) * (k + 2) * ((#s).choose (k + 2) * ((∑ i ∈ s, x i) / #s) ^ (k + 2)) := by
          have hcancel : (#s : ℝ) * ((∑ i ∈ s, x i) / #s) = ∑ i ∈ s, x i :=
            mul_div_cancel₀ _ hn.ne'
          calc ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
                ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1))
              = ((#s).choose (k + 1) * ((#s : ℝ) - (k + 1))) * (∑ i ∈ s, x i) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by ring
            _ = ((#s).choose (k + 2) * (k + 2)) * ((#s : ℝ) * ((∑ i ∈ s, x i) / #s)) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by rw [hc, hcancel]
            _ = _ := by ring
        rw [e2] at e1
        exact le_of_mul_le_mul_left e1 (by positivity)

end Maclaurin

section CylSum

variable {ι : Type*} [DecidableEq ι]

/-- Maclaurin's inequality on one cylinder. -/
theorem cyl_sum_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {fx U : Finset ι} (hd : Disjoint fx U)
    (k : ℕ) :
    ∑ A ∈ U.powersetCard k, ∏ i ∈ fx ∪ A, x i ≤
      (∏ i ∈ fx, x i) * ((#U).choose k * ((∑ i ∈ U, x i) / #U) ^ k) := by
  have h1 : ∑ A ∈ U.powersetCard k, ∏ i ∈ fx ∪ A, x i = (∏ i ∈ fx, x i) * esym x U k := by
    unfold esym
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    exact prod_union (disjoint_of_subset_right (mem_powersetCard.mp hA).1 hd)
  rw [h1]
  exact mul_le_mul_of_nonneg_left (esym_le hx U k) (prod_nonneg fun i _ => hx i)

end CylSum

end TopRows

namespace EarlyRows

section Numerics

/-- `x` rounded down to a multiple of `2^-100`. -/
def flo (x : ℚ) : ℚ := ⌊x * 2 ^ 100⌋ / 2 ^ 100

/-- `x` rounded up to a multiple of `2^-100`. -/
def cei (x : ℚ) : ℚ := ⌈x * 2 ^ 100⌉ / 2 ^ 100

theorem flo_le (x : ℚ) : flo x ≤ x := by
  unfold flo
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_cei (x : ℚ) : x ≤ cei x := by
  unfold cei
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem one_le_flo {x : ℚ} (h : 1 ≤ x) : 1 ≤ flo x := by
  unfold flo
  rw [le_div_iff₀ (by positivity), one_mul]
  have h1 : ((2 ^ 100 : ℤ) : ℚ) ≤ x * 2 ^ 100 := by
    push_cast
    nlinarith
  have h2 := Int.le_floor.mpr h1
  exact_mod_cast h2

/-- The Taylor polynomial of `exp` of degree 15. -/
def tayLo (y : ℚ) : ℚ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
    y ^ 8 / 40320 + y ^ 9 / 362880 + y ^ 10 / 3628800 + y ^ 11 / 39916800 +
    y ^ 12 / 479001600 + y ^ 13 / 6227020800 + y ^ 14 / 87178291200 + y ^ 15 / 1307674368000

/-- The Taylor polynomial with the remainder bound of `Real.exp_bound'`. -/
def tayHi (y : ℚ) : ℚ := tayLo y + y ^ 16 * 17 / (20922789888000 * 16)

/-- `k` squarings, each rounded down. -/
def sqLo : ℕ → ℚ → ℚ
  | 0, v => v
  | k + 1, v => flo (sqLo k v ^ 2)

/-- `k` squarings, each rounded up. -/
def sqHi : ℕ → ℚ → ℚ
  | 0, v => v
  | k + 1, v => cei (sqHi k v ^ 2)

/-- A rational lower bound of `exp x` for `0 ≤ x`. -/
def expLo (x : ℚ) : ℚ := sqLo 6 (flo (tayLo (x / 64)))

/-- A rational upper bound of `exp x` for `0 ≤ x ≤ 64`. -/
def expHi (x : ℚ) : ℚ := sqHi 6 (cei (tayHi (x / 64)))

theorem sqLo_spec (k : ℕ) {v : ℚ} {y : ℝ} (h1 : 1 ≤ v) (h2 : (v : ℝ) ≤ Real.exp y) :
    1 ≤ sqLo k v ∧ ((sqLo k v : ℚ) : ℝ) ≤ Real.exp (2 ^ k * y) := by
  induction k with
  | zero => simpa [sqLo] using And.intro h1 h2
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    have i1' : (1 : ℝ) ≤ (sqLo k v : ℝ) := by exact_mod_cast i1
    refine ⟨one_le_flo (by nlinarith), ?_⟩
    have h3 : ((flo (sqLo k v ^ 2) : ℚ) : ℝ) ≤ ((sqLo k v ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast flo_le _
    have h4 : Real.exp (2 ^ (k + 1) * y) = Real.exp (2 ^ k * y) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h4]
    refine h3.trans ?_
    push_cast
    exact pow_le_pow_left₀ (by linarith) i2 2

theorem sqHi_spec (k : ℕ) {v : ℚ} {y : ℝ} (h2 : Real.exp y ≤ (v : ℝ)) :
    Real.exp (2 ^ k * y) ≤ ((sqHi k v : ℚ) : ℝ) := by
  induction k with
  | zero => simpa [sqHi] using h2
  | succ k ih =>
    have h3 : ((sqHi k v ^ 2 : ℚ) : ℝ) ≤ ((cei (sqHi k v ^ 2) : ℚ) : ℝ) := by
      exact_mod_cast le_cei _
    have h4 : Real.exp (2 ^ (k + 1) * y) = Real.exp (2 ^ k * y) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h4]
    refine le_trans ?_ h3
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos _).le ih 2

theorem tayLo_cast (y : ℚ) :
    ((tayLo y : ℚ) : ℝ) = ∑ m ∈ Finset.range 16, (y : ℝ) ^ m / (m.factorial : ℝ) := by
  unfold tayLo
  push_cast
  simp [Finset.sum_range_succ, Nat.factorial]

theorem one_le_tayLo {y : ℚ} (h : 0 ≤ y) : 1 ≤ tayLo y := by
  unfold tayLo
  have : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg h n
  linarith [this 2, this 3, this 4, this 5, this 6, this 7, this 8, this 9, this 10, this 11,
    this 12, this 13, this 14, this 15,
    div_nonneg (this 2) (by norm_num : (0 : ℚ) ≤ 2)]

theorem expLo_spec {x : ℚ} (h0 : 0 ≤ x) :
    1 ≤ expLo x ∧ ((expLo x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
  have hy : (0 : ℚ) ≤ x / 64 := by positivity
  have h1 : 1 ≤ flo (tayLo (x / 64)) := one_le_flo (one_le_tayLo hy)
  have h2 : ((flo (tayLo (x / 64)) : ℚ) : ℝ) ≤ Real.exp ((x : ℝ) / 64) := by
    have a : ((flo (tayLo (x / 64)) : ℚ) : ℝ) ≤ ((tayLo (x / 64) : ℚ) : ℝ) := by
      exact_mod_cast flo_le _
    refine a.trans ?_
    rw [tayLo_cast]
    push_cast
    exact Real.sum_le_exp_of_nonneg (by positivity) 16
  have h := sqLo_spec 6 h1 h2
  have e : (2 : ℝ) ^ 6 * ((x : ℝ) / 64) = x := by ring
  rw [e] at h
  exact h

theorem expHi_spec {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 64) :
    Real.exp (x : ℝ) ≤ ((expHi x : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx1 : (x : ℝ) ≤ 64 := by exact_mod_cast h1
  have h2 : Real.exp ((x : ℝ) / 64) ≤ ((cei (tayHi (x / 64)) : ℚ) : ℝ) := by
    have a : ((tayHi (x / 64) : ℚ) : ℝ) ≤ ((cei (tayHi (x / 64)) : ℚ) : ℝ) := by
      exact_mod_cast le_cei _
    refine le_trans ?_ a
    have hb := Real.exp_bound' (x := (x : ℝ) / 64) (by positivity) (by linarith) (n := 16)
      (by norm_num)
    refine hb.trans (le_of_eq ?_)
    unfold tayHi
    push_cast
    rw [tayLo_cast]
    push_cast
    norm_num [Nat.factorial]
  have h := sqHi_spec 6 h2
  have e : (2 : ℝ) ^ 6 * ((x : ℝ) / 64) = x := by ring
  rw [e] at h
  exact h

/-- `exp (-x) ≤ 1 / expLo x`. -/
theorem exp_neg_le {x : ℚ} (h0 : 0 ≤ x) : Real.exp (-(x : ℝ)) ≤ ((1 / expLo x : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := expLo_spec h0
  have h1' : (0 : ℝ) < (expLo x : ℝ) := by
    have : (1 : ℝ) ≤ (expLo x : ℝ) := by exact_mod_cast h1
    linarith
  rw [Real.exp_neg]
  push_cast
  rw [one_div]
  exact inv_anti₀ h1' h2

/-- `1 / expHi x ≤ exp (-x)`. -/
theorem le_exp_neg {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 64) :
    ((1 / expHi x : ℚ) : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  have h := expHi_spec h0 h1
  rw [Real.exp_neg]
  push_cast
  rw [one_div]
  exact inv_anti₀ (Real.exp_pos _) h

end Numerics

end EarlyRows

namespace EarlyRows

/-- The arithmetic of ρ_0: `5,242,880 (e^{-t₁²/2V} + e^{-t₂²/2V}) ≤ 0.0032792826` with
`V = 1024·71·64²`, `t₁ = 112,348` and `t₂ = 149,797`. -/
theorem cert0 : 5242880 * (1 / expLo (112348 ^ 2 / (2 * (1024 * (71 * 4096)))) +
    1 / expLo (149797 ^ 2 / (2 * (1024 * (71 * 4096))))) ≤ (3279282600 / 10 ^ 12 : ℚ) := by
  decide +kernel

/-- The arithmetic of ρ_1: `524,288 (e^{-t₁²/2V} + e^{-t₂²/2V}) ≤ 1.5·10^-9` with
`V = 110·31·4²`, `t₁ = 1,912` and `t₂ = 2,185`. -/
theorem cert1 : 524288 * (1 / expLo (1912 ^ 2 / (2 * (110 * (31 * 16)))) +
    1 / expLo (2185 ^ 2 / (2 * (110 * (31 * 16))))) ≤ (1500 / 10 ^ 12 : ℚ) := by
  decide +kernel

end EarlyRows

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

open Finset
open scoped Classical

noncomputable section

namespace AkitaOffset

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

namespace C1

/-- The coefficient of logical digit `4t + j` in committed coordinate `p`
(`pack_tensor_base_lift_i8_digits`, mirrored by `offset/range/gen_inputs.py` `pack`). -/
def packCoef (t j p : ℕ) : ℤ :=
  if t < 16 then
    if j = 0 then (if p = t then 1 else 0)
    else (if p = t + 16 * j then 1 else 0) - (if p = t + 128 - 16 * j then 1 else 0)
  else
    if j = 0 then (if p = t + 48 then 1 else 0)
    else (if p = t + 48 + 16 * j then 1 else 0) + (if p = t + 48 - 16 * j then 1 else 0)

/-- L2: committed cell = pack(logical cell). -/
def pack (l : Fin 128 → ℤ) (p : Fin 128) : ℤ :=
  ∑ t : Fin 32, ∑ j : Fin 4,
    packCoef t j p * l ⟨4 * t.val + j.val, by have h1 := t.isLt; have h2 := j.isLt; omega⟩

/-- The product in `ℤ[X]/(X^d + 1)`. The model tests the integer response; every honest
coordinate has magnitude below `q/2`. -/
def negMul {d : ℕ} (c s : Fin d → ℤ) (k : Fin d) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if (i.val + j.val) % d = k.val then (if i.val + j.val < d then c i * s j else -(c i * s j))
    else 0

/-- The subring embedding `X ↦ X^stride` into dimension `d`. -/
def embed (m stride d : ℕ) (a : Fin m → ℤ) (i : Fin d) : ℤ :=
  if h : i.val % stride = 0 ∧ i.val / stride < m then a ⟨i.val / stride, h.2⟩ else 0

/-- The `m`-subsets of `Fin n` in the colexicographic order. -/
def colexSets (n m : ℕ) : Finset (Colex (Finset (Fin n))) :=
  (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding

/-- The subset of colexicographic rank `r`; empty when `r` is out of range. -/
def colexSet (n m r : ℕ) : Finset (Fin n) :=
  if h : r < #(colexSets n m) then ofColex ((colexSets n m).orderEmbOfFin rfl ⟨r, h⟩)
  else ∅

/-- A signed set: the sign of the `t`-th smallest position is bit `t` of `signs`. -/
def signedMask {n : ℕ} (S : Finset (Fin n)) (signs : ℕ) (i : Fin n) : ℤ :=
  if i ∈ S then (if signs.testBit #(S.filter (· < i)) then -1 else 1) else 0

/-- L11: a candidate of the 31-of-128 family. Its low 31 bits are the signs and the other bits
are the colexicographic rank of the support. -/
def mask31 (cand : ℕ) : Fin 128 → ℤ :=
  signedMask (colexSet 128 31 (cand / 2 ^ 31)) (cand % 2 ^ 31)

/-- L15, L17: the supports of an L0 candidate, 31 positions of weight 1 and 10 of weight 2 among
the 64 of the challenge subring. The notes do not fix the map from the 87-bit rank to the
supports, and ρ_0 is claimed for every such map, so it is a parameter. -/
structure L0Unrank where
  ones : ℕ → Finset (Fin 64)
  twos : ℕ → Finset (Fin 64)
  card_ones : ∀ r, #(ones r) = 31
  card_twos : ∀ r, #(twos r) = 10
  disj : ∀ r, Disjoint (ones r) (twos r)

/-- An L0 candidate: the low 41 bits are the signs, the other 87 bits are the rank. -/
def mask0 (U : L0Unrank) (cand : ℕ) (i : Fin 64) : ℤ :=
  if i ∈ U.ones (cand / 2 ^ 41) then
    signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i
  else if i ∈ U.twos (cand / 2 ^ 41) then
    2 * signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i
  else 0

/-- The root witness: 1,024 blocks of 2,560 ring elements of dimension 2,048, each coefficient a
base-2^7 digit `val − 64 ∈ [−64, 63]`. -/
abbrev S0 : Type := Fin 1024 → Fin 2560 → Fin 2048 → Fin 128

/-- `S_1`: 110 blocks of 256 ring elements of dimension 2,048, digits `val − 4 ∈ [−4, 3]`. -/
abbrev S1 : Type := Fin 110 → Fin 256 → Fin 2048 → Fin 8

/-- `S_2`, logical cells: 30 blocks of 1,024 cells of 128 digits `val − 8 ∈ [−8, 7]`. Every
value of this type is a legal `S_2`. -/
abbrev S2 : Type := Fin 30 → Fin 1024 → Fin 128 → Fin 16

/-- L1: the fold `z[p] = Σ_r c_r · pack(S[r·P + p])` in `ℤ[X]/(X^128 + 1)`. -/
def foldZ {R P : ℕ} (masks : Fin R → Fin 128 → ℤ) (c : ℕ → Fin 128 → ℤ) (p : Fin P) :
    Fin 128 → ℤ :=
  fun k => ∑ r : Fin R, negMul (masks r) (pack (c (r.val * P + p.val))) k

/-- (A3): every coordinate of the tested value lies in the admitted interval. -/
def InRange {P d : ℕ} (lo hi : ℤ) (y : Fin P → Fin d → ℤ) : Prop :=
  ∀ p k, lo ≤ y p k ∧ y p k ≤ hi

/-- The other answers of one attempt (L11): the challenge message, as candidates of 128, 129
and 130 bits, and at L2 to L5 the response offset, one byte per coordinate reduced to the
window (E0: 256, 32, 64 and 64 values). -/
def At : ℕ → Type
  | 0 => Fin 1024 → Fin (2 ^ 128)
  | 1 => Fin 110 → Fin (2 ^ 129)
  | 2 => (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)
  | 3 => (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)
  | 4 => (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)
  | 5 => (Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)
  | _ => Fin 151 → Fin (2 ^ 130)

instance fAt : ∀ h, Fintype (At h)
  | 0 => inferInstanceAs (Fintype (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Fintype (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Fintype ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Fintype ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Fintype ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Fintype ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Fintype (Fin 151 → Fin (2 ^ 130)))

instance nAt : ∀ h, Nonempty (At h)
  | 0 => inferInstanceAs (Nonempty (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Nonempty (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Nonempty ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Nonempty ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Nonempty ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Nonempty ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Nonempty (Fin 151 → Fin (2 ^ 130)))

/-- L15: the L0 response, 2,560 ring elements of dimension 2,048. -/
def z0 (U : L0Unrank) (s : S0) (a : At 0) (p : Fin 2560) : Fin 2048 → ℤ :=
  fun k => ∑ r : Fin 1024,
    negMul (embed 64 32 2048 (mask0 U (a r).val)) (fun j => ((s r p j).val : ℤ) - 64) k

/-- (A3) at L0. -/
def ok0 (U : L0Unrank) (s : S0) (a : At 0) : Prop := InRange (-149796) 112347 (z0 U s a)

/-- L16: the L1 response, 256 ring elements of dimension 2,048. -/
def z1 (s : S1) (a : At 1) (p : Fin 256) : Fin 2048 → ℤ :=
  fun k => ∑ r : Fin 110,
    negMul (embed 128 16 2048 (mask31 (a r).val)) (fun j => ((s r p j).val : ℤ) - 4) k

/-- (A3) at L1. -/
def ok1 (s : S1) (a : At 1) : Prop := InRange (-2184) 1911 (z1 s a)

/-- The logical cells of `S_2`. -/
def cells2 (s : S2) (n : ℕ) (j : Fin 128) : ℤ :=
  if h : n < 30 * 1024 then
    ((s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).val : ℤ) - 8
  else 0

/-- The tested value of L2: `y_2 = z_2 + o^(2)`, with `o^(2)` in `W_2 = [−136, 119]`. -/
def y2 (s : S2) (a : At 2) (p : Fin 1024) (k : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (a.1 r).val) (cells2 s) p k + ((a.2 p k).val - 136)

/-- (A3) at L2. -/
def ok2 (s : S2) (a : At 2) : Prop := InRange (-2184) 1911 (y2 s a)

/-- Row ρ_0: for every unranking map and every root witness, one L0 attempt is rejected with
probability at most `ρ`. -/
def Row0 (ρ : ℝ) : Prop :=
  ∀ (U : L0Unrank) (s : S0), uPr (At 0) (fun a => ¬ ok0 U s a) ≤ ρ

/-- Row ρ_1: for every legal `S_1`. -/
def Row1 (ρ : ℝ) : Prop := ∀ s : S1, uPr (At 1) (fun a => ¬ ok1 s a) ≤ ρ

/-- Row ρ_2: for every legal `S_2`. -/
def Row2 (ρ : ℝ) : Prop := ∀ s : S2, uPr (At 2) (fun a => ¬ ok2 s a) ≤ ρ

end C1

end AkitaOffset

namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### The uniform mean -/

section Mean

/-- The mean of `f` under the uniform law on a finite type. -/
def uE (α : Type) [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

variable {α β : Type} [Fintype α] [Fintype β]

theorem uPr_eq (A : α → Prop) : uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

theorem uPr_mono {A B : α → Prop} (h : ∀ a, A a → B a) : uPr α A ≤ uPr α B := by
  rw [uPr_eq, uPr_eq]
  have hc : #(univ.filter A) ≤ #(univ.filter B) :=
    card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h a ha
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

/-- The union bound. -/
theorem uPr_exists_le {ι : Type} [Fintype ι] (A : ι → α → Prop) :
    uPr α (fun a => ∃ i, A i a) ≤ ∑ i, uPr α (A i) := by
  simp only [uPr_eq]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (card_le_card fun a ha => ?_).trans card_biUnion_le
  simp only [mem_filter, mem_univ, true_and, mem_biUnion] at ha ⊢
  exact ha

/-- Markov's inequality for an indicator. -/
theorem uPr_le_uE {A : α → Prop} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, A a → 1 ≤ f a) :
    uPr α A ≤ uE α f := by
  rw [uPr_eq, uE]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (#(univ.filter A) : ℝ) = ∑ _a ∈ univ.filter A, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ univ.filter A, f a := sum_le_sum fun a ha => h1 a (mem_filter.mp ha).2
    _ ≤ ∑ a, f a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => h0 a

theorem uE_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : uE α f ≤ uE α g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem uE_const [Nonempty α] (c : ℝ) : uE α (fun _ => c) = c := by
  unfold uE
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem uE_const_mul (c : ℝ) (f : α → ℝ) : uE α (fun a => c * f a) = c * uE α f := by
  unfold uE
  rw [← mul_sum, mul_div_assoc]

theorem uE_prod (f : α → ℝ) (g : β → ℝ) :
    uE (α × β) (fun p => f p.1 * g p.2) = uE α f * uE β g := by
  unfold uE
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm, sum_mul_sum]

theorem uE_pi {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → α → ℝ) :
    uE (ι → α) (fun a => ∏ i, g i (a i)) = ∏ i, uE α (g i) := by
  unfold uE
  have h := prod_univ_sum (fun _ : ι => (univ : Finset α)) (fun i c => g i c)
  rw [Fintype.piFinset_univ] at h
  rw [← h, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem uE_eval {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty α] (i : ι) (g : α → ℝ) :
    uE (ι → α) (fun a => g (a i)) = uE α g := by
  have h := uE_pi (α := α) fun j : ι => if j = i then g else fun _ => 1
  have h1 : ∀ a : ι → α, ∏ j, (if j = i then g else fun _ => 1) (a j) = g (a i) := by
    intro a
    rw [prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp only [h1] at h
  rw [h, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, uE_const]
  · simp

theorem uE_fin (n : ℕ) (f : ℕ → ℝ) :
    uE (Fin n) (fun c => f c.val) = (∑ x ∈ range n, f x) / n := by
  unfold uE
  rw [Fin.sum_univ_eq_sum_range, Fintype.card_fin]

theorem sum_range_mul (a b : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ range (a * b), F x = ∑ ρ ∈ range a, ∑ σ ∈ range b, F (ρ * b + σ) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- A uniform candidate is a uniform rank and independent uniform sign bits. -/
theorem uE_cand (N w m : ℕ) (hN : N = 2 ^ w * 2 ^ m) (G : ℕ → ℕ → ℝ) :
    uE (Fin N) (fun c => G (c.val / 2 ^ m) (c.val % 2 ^ m)) =
      (∑ ρ ∈ range (2 ^ w), (∑ σ ∈ range (2 ^ m), G ρ σ) / 2 ^ m) / 2 ^ w := by
  subst hN
  rw [uE_fin (2 ^ w * 2 ^ m) fun x => G (x / 2 ^ m) (x % 2 ^ m), sum_range_mul, ← sum_div]
  push_cast
  rw [div_div, mul_comm ((2 : ℝ) ^ m)]
  congr 1
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun σ hσ => ?_
  have hσ' := mem_range.mp hσ
  have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [show ρ * 2 ^ m + σ = σ + 2 ^ m * ρ by ring, Nat.add_mul_div_left _ _ h2,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hσ', Nat.mod_eq_of_lt hσ', zero_add]

/-- `uE_cand` for a function given pointwise. -/
theorem uE_cand_eq (N w m : ℕ) (hN : N = 2 ^ w * 2 ^ m) (f : Fin N → ℝ) (G : ℕ → ℕ → ℝ)
    (hf : ∀ c : Fin N, f c = G (c.val / 2 ^ m) (c.val % 2 ^ m)) :
    uE (Fin N) f = (∑ ρ ∈ range (2 ^ w), (∑ σ ∈ range (2 ^ m), G ρ σ) / 2 ^ m) / 2 ^ w := by
  rw [← uE_cand N w m hN G]
  exact congrArg (uE (Fin N)) (funext hf)

/-- A bound for every rank bounds the mean over the candidates. -/
theorem uE_cand_le (N w m : ℕ) (hN : N = 2 ^ w * 2 ^ m) (f : Fin N → ℝ) (G : ℕ → ℕ → ℝ)
    (hf : ∀ c : Fin N, f c = G (c.val / 2 ^ m) (c.val % 2 ^ m)) {K : ℝ}
    (hK : ∀ ρ, (∑ σ ∈ range (2 ^ m), G ρ σ) / 2 ^ m ≤ K) : uE (Fin N) f ≤ K := by
  rw [uE_cand_eq N w m hN f G hf]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun ρ _ => hK ρ) (by positivity)).trans
    (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

end Mean

/-! ### Fair sign bits -/

section Bits

/-- The sign that bit `t` of `σ` codes. -/
def sb (σ t : ℕ) : ℝ := if σ.testBit t then -1 else 1

theorem sum_bits (m : ℕ) (β : ℕ → ℝ) :
    ∑ σ ∈ range (2 ^ m), Real.exp (∑ t ∈ range m, sb σ t * β t) =
      2 ^ m * ∏ t ∈ range m, Real.cosh (β t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h1 : ∀ σ ∈ range (2 ^ m), Real.exp (∑ t ∈ range (m + 1), sb σ t * β t) =
        Real.exp (∑ t ∈ range m, sb σ t * β t) * Real.exp (β m) := by
      intro σ hσ
      rw [sum_range_succ, Real.exp_add]
      have : σ.testBit m = false := Nat.testBit_lt_two_pow (mem_range.mp hσ)
      simp [sb, this]
    have h2 : ∀ σ ∈ range (2 ^ m), Real.exp (∑ t ∈ range (m + 1), sb (2 ^ m + σ) t * β t) =
        Real.exp (∑ t ∈ range m, sb σ t * β t) * Real.exp (-β m) := by
      intro σ hσ
      rw [sum_range_succ, Real.exp_add]
      have h3 : σ.testBit m = false := Nat.testBit_lt_two_pow (mem_range.mp hσ)
      have h4 : (2 ^ m + σ).testBit m = true := by
        rw [Nat.testBit_two_pow_add_eq, h3]
        rfl
      have h5 : ∑ t ∈ range m, sb (2 ^ m + σ) t * β t = ∑ t ∈ range m, sb σ t * β t :=
        sum_congr rfl fun t ht => by
          simp only [sb, Nat.testBit_two_pow_add_gt (mem_range.mp ht)]
      rw [h5]
      simp [sb, h4]
    rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_mul, ← sum_mul, ← mul_add, ih, prod_range_succ,
      Real.cosh_eq]
    ring

variable {n : ℕ}

/-- The index of the sign bit of position `i` of a signed set. -/
def idx (S : Finset (Fin n)) (i : Fin n) : ℕ := #(S.filter (· < i))

theorem idx_lt_idx {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hij : i < j) :
    idx S i < idx S j := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hij⟩
  · have := h (mem_filter.mpr ⟨hi, hij⟩)
    exact lt_irrefl _ (mem_filter.mp this).2

theorem idx_lt_card {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : idx S i < #S :=
  card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl _ (mem_filter.mp (h hi)).2⟩

theorem idx_inj {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (h : idx S i = idx S j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (idx_lt_idx hi hlt).ne
  · exact heq
  · exact absurd h (idx_lt_idx hj hgt).ne'

theorem signedMask_cast (S : Finset (Fin n)) (σ : ℕ) (i : Fin n) :
    ((signedMask S σ i : ℤ) : ℝ) = if i ∈ S then sb σ (idx S i) else 0 := by
  unfold signedMask sb idx
  split_ifs <;> simp

/-- The moment generating function of a signed set with fair sign bits. -/
theorem sign_avg (S : Finset (Fin n)) (m : ℕ) (hS : #S ≤ m) (b : Fin n → ℝ) :
    (∑ σ ∈ range (2 ^ m), Real.exp (∑ i, ((signedMask S σ i : ℤ) : ℝ) * b i)) / 2 ^ m =
      ∏ i ∈ S, Real.cosh (b i) := by
  set β : ℕ → ℝ := fun t => ∑ i ∈ S.filter (fun i => idx S i = t), b i with hβ
  have hmaps : ∀ i ∈ S, idx S i ∈ range m := fun i hi =>
    mem_range.mpr ((idx_lt_card hi).trans_le hS)
  have h1 : ∀ σ : ℕ, ∑ i, ((signedMask S σ i : ℤ) : ℝ) * b i = ∑ t ∈ range m, sb σ t * β t := by
    intro σ
    simp_rw [signedMask_cast, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun t _ => ?_
    rw [hβ, mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [h1]
  rw [sum_bits, mul_div_cancel_left₀ _ (by positivity), ← prod_fiberwise_of_maps_to hmaps]
  refine prod_congr rfl fun t _ => ?_
  rcases (S.filter fun i => idx S i = t).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simp [hβ, he]
  · have hsing : (S.filter fun i => idx S i = t) = {i} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
      have hi' := mem_filter.mp hi
      have hj' := mem_filter.mp hj
      exact idx_inj hj'.1 hi'.1 (hj'.2.trans hi'.2.symm)
    simp [hβ, hsing]

theorem prod_cosh_le_exp {ι : Type} (S : Finset ι) (y : ι → ℝ) :
    ∏ i ∈ S, Real.cosh (y i) ≤ Real.exp ((∑ i ∈ S, y i ^ 2) / 2) := by
  rw [sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _

end Bits

/-! ### The negacyclic product -/

section Nega

variable {d : ℕ}

/-- The cell `s` as the challenge sees it at coefficient `k` of the product: the coefficient of
`c i` in `negMul c s k`. -/
def tw (s : Fin d → ℤ) (k i : Fin d) : ℤ :=
  ∑ j : Fin d, if (i.val + j.val) % d = k.val then (if i.val + j.val < d then s j else -s j)
    else 0

theorem negMul_eq (c s : Fin d → ℤ) (k : Fin d) : negMul c s k = ∑ i, c i * tw s k i := by
  unfold negMul tw
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The position that meets `i` at coefficient `k`. -/
def flip (k i : Fin d) : Fin d :=
  ⟨if i.val ≤ k.val then k.val - i.val else k.val + d - i.val, by
    have := i.isLt
    have := k.isLt
    split_ifs <;> omega⟩

theorem mod_two {x d : ℕ} (hx : x < 2 * d) : x % d = if x < d then x else x - d := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h)]
    exact Nat.mod_eq_of_lt (by omega)

theorem tw_eq (s : Fin d → ℤ) (k i : Fin d) :
    tw s k i = if i ≤ k then s (flip k i) else -s (flip k i) := by
  have hi := i.isLt
  have hk := k.isLt
  unfold tw
  rw [sum_eq_single (flip k i)]
  · have hf := (flip k i).isLt
    have hv : (flip k i).val = if i.val ≤ k.val then k.val - i.val else k.val + d - i.val := rfl
    have hm := mod_two (x := i.val + (flip k i).val) (d := d) (by omega)
    by_cases hik : i ≤ k
    · have hik' : i.val ≤ k.val := hik
      simp only [hik', ↓reduceIte] at hv
      have h2 : i.val + (flip k i).val < d := by omega
      have h1 : (i.val + (flip k i).val) % d = k.val := by
        rw [hm]
        simp only [h2, ↓reduceIte]
        omega
      simp only [h1, h2, hik, ↓reduceIte]
    · have hik' : ¬ i.val ≤ k.val := hik
      simp only [hik', ↓reduceIte] at hv
      have h2 : ¬ i.val + (flip k i).val < d := by omega
      have h1 : (i.val + (flip k i).val) % d = k.val := by
        rw [hm]
        simp only [h2, ↓reduceIte]
        omega
      simp only [h1, h2, hik, ↓reduceIte]
  · intro j _ hj
    have hjl := j.isLt
    have hm := mod_two (x := i.val + j.val) (d := d) (by omega)
    have hne : ¬ (i.val + j.val) % d = k.val := by
      intro h
      apply hj
      apply Fin.ext
      simp only [flip]
      split_ifs at hm ⊢ <;> omega
    simp only [hne, ↓reduceIte]
  · simp

theorem flip_flip (k i : Fin d) : flip k (flip k i) = i := by
  have hi := i.isLt
  have hk := k.isLt
  apply Fin.ext
  simp only [flip]
  split_ifs <;> omega

/-- `flip k` as a permutation. -/
def flipEquiv (k : Fin d) : Fin d ≃ Fin d := ⟨flip k, flip k, flip_flip k, flip_flip k⟩

theorem sum_tw (s : Fin d → ℤ) (k : Fin d) (g : ℤ → ℝ) (hg : ∀ x, g (-x) = g x) :
    ∑ i, g (tw s k i) = ∑ j, g (s j) := by
  rw [← Equiv.sum_comp (flipEquiv k) fun j => g (s j)]
  refine sum_congr rfl fun i _ => ?_
  rw [tw_eq]
  split_ifs
  · rfl
  · rw [hg]
    rfl

theorem tw_sq_le (s : Fin d → ℤ) (k i : Fin d) {M : ℤ} (hs : ∀ j, s j ^ 2 ≤ M) :
    tw s k i ^ 2 ≤ M := by
  rw [tw_eq]
  split_ifs
  · exact hs _
  · rw [neg_sq]
    exact hs _

/-- The product with an embedded challenge reads one cell coefficient per challenge
coefficient. -/
theorem negMul_embed (m stride : ℕ) (hd : m * stride = d) (hs : 0 < stride) (a : Fin m → ℤ)
    (s : Fin d → ℤ) (k : Fin d) :
    negMul (embed m stride d a) s k =
      ∑ i : Fin m, a i * tw s k ⟨i.val * stride, by
        have := i.isLt
        calc i.val * stride < m * stride := Nat.mul_lt_mul_of_pos_right this hs
          _ = d := hd⟩ := by
  rw [negMul_eq]
  let emb : Fin m ↪ Fin d :=
    ⟨fun i => ⟨i.val * stride, by
        have := i.isLt
        calc i.val * stride < m * stride := Nat.mul_lt_mul_of_pos_right this hs
          _ = d := hd⟩,
      fun i j h => Fin.ext (Nat.eq_of_mul_eq_mul_right hs (Fin.mk.inj h))⟩
  have hval : ∀ i : Fin m, embed m stride d a (emb i) = a i := by
    intro i
    unfold embed
    have hc : (emb i).val % stride = 0 ∧ (emb i).val / stride < m :=
      ⟨Nat.mul_mod_left _ _, by
        show i.val * stride / stride < m
        rw [Nat.mul_div_cancel _ hs]
        exact i.isLt⟩
    rw [dite_eq_left_of_eq_true (eq_true hc)]
    congr 1
    apply Fin.ext
    show i.val * stride / stride = i.val
    exact Nat.mul_div_cancel _ hs
  have h1 : ∑ i : Fin m, a i * tw s k (emb i) =
      ∑ x ∈ univ.map emb, embed m stride d a x * tw s k x := by
    rw [sum_map]
    exact sum_congr rfl fun i _ => by rw [hval]
  show _ = ∑ i : Fin m, a i * tw s k (emb i)
  rw [h1]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => ?_
  have h0 : embed m stride d a x = 0 := by
    unfold embed
    have hn : ¬ (x.val % stride = 0 ∧ x.val / stride < m) := by
      rintro ⟨h2, h3⟩
      apply hx
      rw [mem_map]
      refine ⟨⟨x.val / stride, h3⟩, mem_univ _, ?_⟩
      apply Fin.ext
      show x.val / stride * stride = x.val
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
    rw [dite_eq_right_of_eq_false (eq_false hn)]
  rw [h0, zero_mul]

end Nega

end EarlyRows

namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### ρ_0 and ρ_1: Hoeffding's bound per coordinate (`carry/argument.md`, line 37) -/

section Hoeffding

theorem uE_nonneg {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uE α f :=
  div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem uPr_or_le {α : Type} [Fintype α] (A B : α → Prop) :
    uPr α (fun a => A a ∨ B a) ≤ uPr α A + uPr α B := by
  simp only [uPr_eq]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at ha ⊢
  exact ha

/-- A signed set with fair sign bits and squared weights summing to at most `V` has moment
generating function at most `exp (V / 2)`. -/
theorem signed_mgf {n : ℕ} (S : Finset (Fin n)) (m : ℕ) (hS : #S ≤ m) (b : Fin n → ℝ) {V : ℝ}
    (hV : ∑ i ∈ S, b i ^ 2 ≤ V) :
    (∑ σ ∈ range (2 ^ m), Real.exp (∑ i, ((signedMask S σ i : ℤ) : ℝ) * b i)) / 2 ^ m ≤
      Real.exp (V / 2) := by
  rw [sign_avg S m hS b]
  exact (prod_cosh_le_exp S b).trans (Real.exp_le_exp.mpr (by linarith))

/-- Chernoff's bound with the Hoeffding moment bound, for a sum over independent rows, in either
direction (`σ = ±1`). -/
theorem tail_le {R : ℕ} (hR : 0 < R) {α : Type} [Fintype α] (X : Fin R → α → ℝ) {v : ℝ}
    (hv : 0 < v)
    (hm : ∀ r (θ : ℝ), uE α (fun c => Real.exp (θ * X r c)) ≤ Real.exp (θ ^ 2 * v / 2))
    {t : ℝ} (ht : 0 ≤ t) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    uPr (Fin R → α) (fun a => t ≤ σ * ∑ r, X r (a r)) ≤ Real.exp (-t ^ 2 / (2 * (R * v))) := by
  have hRv : (0 : ℝ) < R * v := mul_pos (by exact_mod_cast hR) hv
  set θ : ℝ := t / (R * v) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ht hRv.le
  refine (uPr_le_uE (f := fun a => Real.exp (-(θ * t)) * ∏ r, Real.exp (θ * σ * X r (a r)))
    (fun a => by positivity) fun a ha => ?_).trans ?_
  · rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.one_le_exp
    have e : ∑ r, θ * σ * X r (a r) = θ * (σ * ∑ r, X r (a r)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have := mul_le_mul_of_nonneg_left ha hθ0
    linarith
  · rw [uE_const_mul, uE_pi fun r c => Real.exp (θ * σ * X r c)]
    have h1 : ∏ r : Fin R, uE α (fun c => Real.exp (θ * σ * X r c)) ≤
        ∏ _r : Fin R, Real.exp ((θ * σ) ^ 2 * v / 2) :=
      Finset.prod_le_prod₀ (fun r _ => uE_nonneg fun c => (Real.exp_pos _).le) fun r _ => hm r _
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add, mul_pow, hσ,
      hθ]
    congr 1
    field_simp
    ring

/-- The response of a fold whose coordinates are sums over independent rows with a Hoeffding
moment bound leaves `[lo, hi]` with probability at most the union of the two tails over all
coordinates. -/
theorem hoeffding_rows {R P d : ℕ} (hR : 0 < R) {α : Type} [Fintype α]
    (z : (Fin R → α) → Fin P → Fin d → ℤ) (X : Fin P → Fin d → Fin R → α → ℝ)
    (hz : ∀ a p k, ((z a p k : ℤ) : ℝ) = ∑ r, X p k r (a r)) {v : ℝ} (hv : 0 < v)
    (hm : ∀ p k r (θ : ℝ), uE α (fun c => Real.exp (θ * X p k r c)) ≤ Real.exp (θ ^ 2 * v / 2))
    (lo hi : ℤ) (hlo : lo ≤ 1) (hhi : -1 ≤ hi) :
    uPr (Fin R → α) (fun a => ¬ InRange lo hi (z a)) ≤
      ((P * d : ℕ) : ℝ) * (Real.exp (-((hi + 1 : ℤ) : ℝ) ^ 2 / (2 * (R * v))) +
        Real.exp (-((1 - lo : ℤ) : ℝ) ^ 2 / (2 * (R * v)))) := by
  have hcov : ∀ a, ¬ InRange lo hi (z a) → ∃ pk : Fin P × Fin d,
      (((hi + 1 : ℤ) : ℝ) ≤ 1 * ∑ r, X pk.1 pk.2 r (a r)) ∨
        (((1 - lo : ℤ) : ℝ) ≤ -1 * ∑ r, X pk.1 pk.2 r (a r)) := by
    intro a ha
    simp only [InRange, not_forall] at ha
    obtain ⟨p, k, h⟩ := ha
    refine ⟨(p, k), ?_⟩
    rw [← hz a p k]
    by_cases h1 : lo ≤ z a p k
    · left
      have h2 : ¬ z a p k ≤ hi := fun h' => h ⟨h1, h'⟩
      have h3 : hi + 1 ≤ z a p k := by omega
      have : ((hi + 1 : ℤ) : ℝ) ≤ ((z a p k : ℤ) : ℝ) := by exact_mod_cast h3
      linarith
    · right
      have h3 : 1 - lo ≤ -z a p k := by omega
      have : ((1 - lo : ℤ) : ℝ) ≤ ((-z a p k : ℤ) : ℝ) := by exact_mod_cast h3
      push_cast at this ⊢
      linarith
  refine (uPr_mono hcov).trans ((uPr_exists_le _).trans ?_)
  have hterm : ∀ pk : Fin P × Fin d,
      uPr (Fin R → α) (fun a => (((hi + 1 : ℤ) : ℝ) ≤ 1 * ∑ r, X pk.1 pk.2 r (a r)) ∨
        (((1 - lo : ℤ) : ℝ) ≤ -1 * ∑ r, X pk.1 pk.2 r (a r))) ≤
      Real.exp (-((hi + 1 : ℤ) : ℝ) ^ 2 / (2 * (R * v))) +
        Real.exp (-((1 - lo : ℤ) : ℝ) ^ 2 / (2 * (R * v))) := by
    intro pk
    refine (uPr_or_le _ _).trans (add_le_add ?_ ?_)
    · exact tail_le hR (X pk.1 pk.2) hv (hm pk.1 pk.2)
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ hi + 1)) (by norm_num)
    · exact tail_le hR (X pk.1 pk.2) hv (hm pk.1 pk.2)
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ 1 - lo)) (by norm_num)
  refine (sum_le_sum fun pk _ => hterm pk).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]

/-- The weight of position `i` of an L0 mask of rank `ρ`. -/
def w0 (U : L0Unrank) (ρ : ℕ) (i : Fin 64) : ℝ := if i ∈ U.ones ρ then 1 else 2

theorem mask0_cast_aux (U : L0Unrank) (ρ σ : ℕ) (i : Fin 64) :
    (((if i ∈ U.ones ρ then signedMask (U.ones ρ ∪ U.twos ρ) σ i
      else if i ∈ U.twos ρ then 2 * signedMask (U.ones ρ ∪ U.twos ρ) σ i else 0 : ℤ)) : ℝ) =
      ((signedMask (U.ones ρ ∪ U.twos ρ) σ i : ℤ) : ℝ) * w0 U ρ i := by
  unfold w0
  by_cases h1 : i ∈ U.ones ρ
  · simp only [h1, ↓reduceIte, mul_one]
  · by_cases h2 : i ∈ U.twos ρ
    · simp only [h1, h2, ↓reduceIte]
      push_cast
      ring
    · have h3 : signedMask (U.ones ρ ∪ U.twos ρ) σ i = 0 := by
        unfold signedMask
        simp only [mem_union, h1, h2, or_self, ↓reduceIte]
      simp only [h1, h2, ↓reduceIte, h3, Int.cast_zero, zero_mul]

theorem mask0_cast (U : L0Unrank) (cand : ℕ) (i : Fin 64) :
    ((mask0 U cand i : ℤ) : ℝ) =
      ((signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i : ℤ) : ℝ) *
        w0 U (cand / 2 ^ 41) i :=
  mask0_cast_aux U _ _ i

/-- One L0 mask (L15, L17): 31 entries `±1` and 10 entries `±2` with fair signs, against cell
coefficients of square at most `M`. -/
theorem mask0_mgf (N : ℕ) (hN : N = 2 ^ 87 * 2 ^ 41) (U : L0Unrank) (t : Fin 64 → ℝ) {M : ℝ}
    (ht : ∀ i, t i ^ 2 ≤ M) (θ : ℝ) :
    uE (Fin N) (fun c => Real.exp (θ * ∑ i, ((mask0 U c.val i : ℤ) : ℝ) * t i)) ≤
      Real.exp (θ ^ 2 * (71 * M) / 2) := by
  refine uE_cand_le N 87 41 hN _
    (fun ρ σ => Real.exp (∑ i, ((signedMask (U.ones ρ ∪ U.twos ρ) σ i : ℤ) : ℝ) *
      (θ * (w0 U ρ i * t i)))) (fun c => ?_) fun ρ => ?_
  · rw [mul_sum]
    refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
    rw [mask0_cast]
    ring
  · refine signed_mgf _ 41 ?_ _ ?_
    · exact (card_union_le _ _).trans (by rw [U.card_ones, U.card_twos])
    · rw [sum_union (U.disj ρ)]
      have h1 : ∑ i ∈ U.ones ρ, (θ * (w0 U ρ i * t i)) ^ 2 ≤ ∑ _i ∈ U.ones ρ, θ ^ 2 * M := by
        refine sum_le_sum fun i hi => ?_
        simp only [w0, hi, ↓reduceIte, one_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg θ)
      have h2 : ∑ i ∈ U.twos ρ, (θ * (w0 U ρ i * t i)) ^ 2 ≤ ∑ _i ∈ U.twos ρ, θ ^ 2 * (4 * M) := by
        refine sum_le_sum fun i hi => ?_
        have hno : i ∉ U.ones ρ := fun h => (disjoint_left.mp (U.disj ρ) h) hi
        simp only [w0, hno, ↓reduceIte, mul_pow]
        have := mul_le_mul_of_nonneg_left (ht i) (sq_nonneg θ)
        nlinarith
      rw [sum_const, U.card_ones, nsmul_eq_mul] at h1
      rw [sum_const, U.card_twos, nsmul_eq_mul] at h2
      push_cast at h1 h2
      linarith

theorem card_colexSet_le (n m r : ℕ) : #(colexSet n m r) ≤ m := by
  unfold colexSet
  split_ifs with h
  · have hmem := orderEmbOfFin_mem (colexSets n m) rfl ⟨r, h⟩
    obtain ⟨A, hA, hAe⟩ := mem_map.mp
      (show _ ∈ (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding from hmem)
    rw [← hAe]
    exact (mem_powersetCard.mp hA).2.le
  · simp

/-- One L1 mask (L16, L17): at most 31 entries `±1` with fair signs. -/
theorem mask31_mgf (N : ℕ) (hN : N = 2 ^ 98 * 2 ^ 31) (t : Fin 128 → ℝ) {M : ℝ}
    (ht : ∀ i, t i ^ 2 ≤ M) (θ : ℝ) :
    uE (Fin N) (fun c => Real.exp (θ * ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t i)) ≤
      Real.exp (θ ^ 2 * (31 * M) / 2) := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (ht ⟨0, by norm_num⟩)
  refine uE_cand_le N 98 31 hN _
    (fun ρ σ => Real.exp (∑ i, ((signedMask (colexSet 128 31 ρ) σ i : ℤ) : ℝ) * (θ * t i)))
    (fun c => ?_) fun ρ => ?_
  · rw [mul_sum]
    refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
    rw [mask31]
    ring
  · refine signed_mgf _ 31 (card_colexSet_le _ _ _) _ ?_
    have h1 : ∑ i ∈ colexSet 128 31 ρ, (θ * t i) ^ 2 ≤ ∑ _i ∈ colexSet 128 31 ρ, θ ^ 2 * M := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg θ)
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : (#(colexSet 128 31 ρ) : ℝ) ≤ 31 := by exact_mod_cast card_colexSet_le 128 31 ρ
    have h3 : 0 ≤ θ ^ 2 * M := mul_nonneg (sq_nonneg θ) hM
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 h3).trans (le_of_eq (by ring)))

/-- The L0 cell digits `val − 64`. -/
def dig0 (s : S0) (r : Fin 1024) (p : Fin 2560) (j : Fin 2048) : ℤ := ((s r p j).val : ℤ) - 64

/-- The L1 cell digits `val − 4`. -/
def dig1 (s : S1) (r : Fin 110) (p : Fin 256) (j : Fin 2048) : ℤ := ((s r p j).val : ℤ) - 4

theorem dig0_sq (s : S0) (r : Fin 1024) (p : Fin 2560) (j : Fin 2048) : dig0 s r p j ^ 2 ≤ 4096 := by
  have := (s r p j).isLt
  unfold dig0
  nlinarith

theorem dig1_sq (s : S1) (r : Fin 110) (p : Fin 256) (j : Fin 2048) : dig1 s r p j ^ 2 ≤ 16 := by
  have := (s r p j).isLt
  unfold dig1
  nlinarith

/-- The contribution of block `r` to coordinate `(p, k)` of the L0 response. -/
def X0 (U : L0Unrank) (s : S0) (p : Fin 2560) (k : Fin 2048) (r : Fin 1024) (c : Fin (2 ^ 128)) :
    ℝ :=
  ∑ i : Fin 64, ((mask0 U c.val i : ℤ) : ℝ) *
    ((tw (dig0 s r p) k ⟨i.val * 32, by have := i.isLt; omega⟩ : ℤ) : ℝ)

/-- The contribution of block `r` to coordinate `(p, k)` of the L1 response. -/
def X1 (s : S1) (p : Fin 256) (k : Fin 2048) (r : Fin 110) (c : Fin (2 ^ 129)) : ℝ :=
  ∑ i : Fin 128, ((mask31 c.val i : ℤ) : ℝ) *
    ((tw (dig1 s r p) k ⟨i.val * 16, by have := i.isLt; omega⟩ : ℤ) : ℝ)

theorem X0_mgf (U : L0Unrank) (s : S0) (p : Fin 2560) (k : Fin 2048) (r : Fin 1024) (θ : ℝ) :
    uE (Fin (2 ^ 128)) (fun c => Real.exp (θ * X0 U s p k r c)) ≤
      Real.exp (θ ^ 2 * (71 * 4096) / 2) :=
  mask0_mgf (2 ^ 128) (by norm_num) U
    (fun i => ((tw (dig0 s r p) k ⟨i.val * 32, by have := i.isLt; omega⟩ : ℤ) : ℝ))
    (fun i => by exact_mod_cast tw_sq_le (dig0 s r p) k _ (dig0_sq s r p)) θ

theorem X1_mgf (s : S1) (p : Fin 256) (k : Fin 2048) (r : Fin 110) (θ : ℝ) :
    uE (Fin (2 ^ 129)) (fun c => Real.exp (θ * X1 s p k r c)) ≤
      Real.exp (θ ^ 2 * (31 * 16) / 2) :=
  mask31_mgf (2 ^ 129) (by norm_num)
    (fun i => ((tw (dig1 s r p) k ⟨i.val * 16, by have := i.isLt; omega⟩ : ℤ) : ℝ))
    (fun i => by exact_mod_cast tw_sq_le (dig1 s r p) k _ (dig1_sq s r p)) θ

/-- **ρ_0 before the numerics.** -/
theorem row0_exp (U : L0Unrank) (s : S0) :
    uPr (At 0) (fun a => ¬ ok0 U s a) ≤
      5242880 * (Real.exp (-(112348 ^ 2 / (2 * (1024 * (71 * 4096)) : ℚ) : ℚ)) +
        Real.exp (-(149797 ^ 2 / (2 * (1024 * (71 * 4096)) : ℚ) : ℚ))) := by
  have h := hoeffding_rows (R := 1024) (P := 2560) (d := 2048) (by norm_num)
    (α := Fin (2 ^ 128)) (fun a => z0 U s a) (X0 U s)
    (fun a p k => by
      unfold z0 X0
      push_cast
      refine sum_congr rfl fun r _ => ?_
      rw [negMul_embed 64 32 (by norm_num) (by norm_num)]
      push_cast
      rfl)
    (v := 71 * 4096) (by norm_num) (X0_mgf U s)
    (-149796) 112347 (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  push_cast
  norm_num

/-- **ρ_1 before the numerics.** -/
theorem row1_exp (s : S1) :
    uPr (At 1) (fun a => ¬ ok1 s a) ≤
      524288 * (Real.exp (-(1912 ^ 2 / (2 * (110 * (31 * 16)) : ℚ) : ℚ)) +
        Real.exp (-(2185 ^ 2 / (2 * (110 * (31 * 16)) : ℚ) : ℚ))) := by
  have h := hoeffding_rows (R := 110) (P := 256) (d := 2048) (by norm_num)
    (α := Fin (2 ^ 129)) (fun a => z1 s a) (X1 s)
    (fun a p k => by
      unfold z1 X1
      push_cast
      refine sum_congr rfl fun r _ => ?_
      rw [negMul_embed 128 16 (by norm_num) (by norm_num)]
      push_cast
      rfl)
    (v := 31 * 16) (by norm_num) (X1_mgf s)
    (-2184) 1911 (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  push_cast
  norm_num

/-- **Row ρ_0** (`completeness-final.md` Section 7, `carry/argument.md` line 37). -/
theorem row0 : Row0 0.003279282600 := by
  intro U s
  refine (row0_exp U s).trans ?_
  have h1 := exp_neg_le (x := 112348 ^ 2 / (2 * (1024 * (71 * 4096)))) (by norm_num)
  have h2 := exp_neg_le (x := 149797 ^ 2 / (2 * (1024 * (71 * 4096)))) (by norm_num)
  have hc : ((5242880 * (1 / expLo (112348 ^ 2 / (2 * (1024 * (71 * 4096)))) +
      1 / expLo (149797 ^ 2 / (2 * (1024 * (71 * 4096))))) : ℚ) : ℝ) ≤
      ((3279282600 / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast cert0
  push_cast at h1 h2 hc ⊢
  norm_num at h1 h2 hc ⊢
  linarith

/-- **Row ρ_1**. -/
theorem row1 : Row1 0.000000001500 := by
  intro s
  refine (row1_exp s).trans ?_
  have h1 := exp_neg_le (x := 1912 ^ 2 / (2 * (110 * (31 * 16)))) (by norm_num)
  have h2 := exp_neg_le (x := 2185 ^ 2 / (2 * (110 * (31 * 16)))) (by norm_num)
  have hc : ((524288 * (1 / expLo (1912 ^ 2 / (2 * (110 * (31 * 16)))) +
      1 / expLo (2185 ^ 2 / (2 * (110 * (31 * 16))))) : ℚ) : ℝ) ≤
      ((1500 / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast cert1
  push_cast at h1 h2 hc ⊢
  norm_num at h1 h2 hc ⊢
  linarith

end Hoeffding

end EarlyRows

namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### The colex law: the supports of rank below a given support are a disjoint union of
cylinders (`range.md` H1) -/

section ColexLaw

variable {n : ℕ}

/-- The supports of weight `w` below `As` in the colex order. -/
def below (w : ℕ) (As : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (powersetCard w univ).filter fun A => toColex A < toColex As

/-- `A` agrees with `As` above `m` and misses `m`. -/
def InCyl (As : Finset (Fin n)) (m : Fin n) (A : Finset (Fin n)) : Prop :=
  m ∉ A ∧ A.filter (m < ·) = As.filter (m < ·)

theorem lt_iff_cyl (As A : Finset (Fin n)) :
    toColex A < toColex As ↔ ∃ m ∈ As, InCyl As m A := by
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m, (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2, h⟩
  · rintro ⟨m, hm, h1, h2⟩
    exact ⟨m, mem_sdiff.mpr ⟨hm, h1⟩, h2⟩

theorem cyl_unique {As A : Finset (Fin n)} {m m' : Fin n} (hm : m ∈ As) (hm' : m' ∈ As)
    (h : InCyl As m A) (h' : InCyl As m' A) : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have h1 : m' ∈ As.filter (m < ·) := mem_filter.mpr ⟨hm', hlt⟩
    rw [← h.2] at h1
    exact absurd (mem_filter.mp h1).1 h'.1
  · exact heq
  · have h1 : m ∈ As.filter (m' < ·) := mem_filter.mpr ⟨hm, hgt⟩
    rw [← h'.2] at h1
    exact absurd (mem_filter.mp h1).1 h.1

/-- The free positions of the cylinder at `m`. -/
def freeOf (m : Fin n) : Finset (Fin n) := univ.filter fun i => i.val < m.val

theorem card_freeOf (m : Fin n) : #(freeOf m) = m.val := by
  unfold freeOf
  rw [Fin.card_filter_val_lt, min_eq_right m.isLt.le]

theorem card_fix_add {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w) (m : Fin n) :
    #(As.filter (m < ·)) + #(As.filter (· ≤ m)) = w := by
  rw [← hAs, ← card_filter_add_card_filter_not (s := As) (fun x => m < x)]
  congr 2
  ext x
  simp only [mem_filter, not_lt]

/-- One cylinder: the supports that agree with `As` above `m` and miss `m` are the unions of the
fixed part with a subset of the positions below `m`. -/
theorem sum_cyl {M : Type*} [AddCommMonoid M] {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w)
    (m : Fin n) (G : Finset (Fin n) → M) :
    ∑ A ∈ (powersetCard w univ).filter (InCyl As m), G A =
      ∑ B ∈ powersetCard #(As.filter (· ≤ m)) (freeOf m), G (As.filter (m < ·) ∪ B) := by
  symm
  have hc := card_fix_add hAs m
  refine sum_bij' (fun B _ => As.filter (m < ·) ∪ B) (fun A _ => A.filter (· < m)) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBs, hBc⟩ := mem_powersetCard.mp hB
    have hBlt : ∀ x ∈ B, x < m := fun x hx => (mem_filter.mp (hBs hx)).2
    have hdis : Disjoint (As.filter (m < ·)) B := by
      rw [disjoint_left]
      intro x hx hxB
      exact lt_asymm (mem_filter.mp hx).2 (hBlt x hxB)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis, hBc, hc]
    · intro hmem
      rcases mem_union.mp hmem with h | h
      · exact lt_irrefl _ (mem_filter.mp h).2
      · exact lt_irrefl _ (hBlt m h)
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (lt_asymm (hBlt x h))
      · intro h
        exact ⟨Or.inl h, h.2⟩
  · intro A hA
    obtain ⟨hAp, hmA, hfix⟩ := mem_filter.mp hA
    have hAc := (mem_powersetCard.mp hAp).2
    refine mem_powersetCard.mpr ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, ?_⟩
    have h1 := card_filter_add_card_filter_not (s := A) (fun x => x < m)
    have h2 : A.filter (fun x => ¬ x < m) = As.filter (m < ·) := by
      rw [← hfix]
      ext x
      simp only [mem_filter, not_lt]
      constructor
      · rintro ⟨hx, hle⟩
        exact ⟨hx, lt_of_le_of_ne hle fun h => hmA (h ▸ hx)⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, hlt.le⟩
    rw [h2, hAc] at h1
    omega
  · intro B hB
    obtain ⟨hBs, -⟩ := mem_powersetCard.mp hB
    have hBlt : ∀ x ∈ B, x < m := fun x hx => (mem_filter.mp (hBs hx)).2
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd hx (lt_asymm h.2)
      · exact h
    · intro h
      exact ⟨Or.inr h, hBlt x h⟩
  · intro A hA
    obtain ⟨-, hmA, hfix⟩ := mem_filter.mp hA
    rw [← hfix]
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases lt_trichotomy m x with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd (h ▸ hx) hmA
      · exact Or.inr ⟨hx, h⟩
  · intro B _
    rfl

/-- The cylinder decomposition of the supports below `As`. -/
theorem sum_below {M : Type*} [AddCommMonoid M] {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w)
    (G : Finset (Fin n) → M) :
    ∑ A ∈ below w As, G A =
      ∑ m ∈ As, ∑ B ∈ powersetCard #(As.filter (· ≤ m)) (freeOf m), G (As.filter (m < ·) ∪ B) := by
  have h1 : ∀ A ∈ below w As, G A = ∑ m ∈ As, if InCyl As m A then G A else 0 := by
    intro A hA
    obtain ⟨m0, hm0, hc0⟩ := (lt_iff_cyl As A).mp (mem_filter.mp hA).2
    rw [sum_eq_single_of_mem m0 hm0]
    · simp only [hc0, ↓reduceIte]
    · intro m hm hne
      have : ¬ InCyl As m A := fun h => hne (cyl_unique hm hm0 h hc0)
      simp only [this, ↓reduceIte]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter, ← sum_cyl hAs m G]
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [below, mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (lt_iff_cyl As A).mpr ⟨m, hm, h2⟩⟩, h2⟩

theorem card_below {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w) :
    #(below w As) = ∑ m ∈ As, m.val.choose #(As.filter (· ≤ m)) := by
  rw [card_eq_sum_ones, sum_below hAs]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_const, card_powersetCard, card_freeOf, smul_eq_mul, mul_one]

/-- The supports of rank below the rank of `As` are the supports below `As`. -/
theorem sum_colexSet {M : Type*} [AddCommMonoid M] {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w)
    (G : Finset (Fin n) → M) :
    ∑ r ∈ range #(below w As), G (colexSet n w r) = ∑ A ∈ below w As, G A := by
  set e := (colexSets n w).orderEmbOfFin rfl with he
  have hmemAs : toColex As ∈ colexSets n w :=
    mem_map.mpr ⟨As, mem_powersetCard.mpr ⟨subset_univ _, hAs⟩, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, e i0 = toColex As := by
    have h := range_orderEmbOfFin (colexSets n w) rfl
    have h2 : toColex As ∈ Set.range e := by
      rw [he, h]
      exact hmemAs
    exact h2
  have himg : below w As = (Iio i0).image fun j => ofColex (e j) := by
    ext A
    simp only [below, mem_filter, mem_image, mem_Iio]
    constructor
    · rintro ⟨hA, hlt⟩
      have hA' : toColex A ∈ colexSets n w := mem_map.mpr ⟨A, hA, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, e j = toColex A := by
        have h := range_orderEmbOfFin (colexSets n w) rfl
        have h2 : toColex A ∈ Set.range e := by
          rw [he, h]
          exact hA'
        exact h2
      refine ⟨j, ?_, by rw [hj]; rfl⟩
      rw [← hj, ← hi0] at hlt
      exact e.lt_iff_lt.mp hlt
    · rintro ⟨j, hj, rfl⟩
      have hmem := orderEmbOfFin_mem (colexSets n w) rfl j
      obtain ⟨A', hA', hAe⟩ := mem_map.mp
        (show _ ∈ (powersetCard w (univ : Finset (Fin n))).map toColex.toEmbedding from hmem)
      refine ⟨?_, ?_⟩
      · rw [← he] at hAe
        rw [← hAe]
        exact hA'
      · rw [← hi0]
        exact e.lt_iff_lt.mpr hj
  have hinj : Function.Injective fun j => ofColex (e j) := fun a b h =>
    e.injective (ofColex.injective h)
  have hcard : #(below w As) = i0.val := by
    rw [himg, card_image_of_injective _ hinj, Fin.card_Iio]
  rw [hcard, himg, sum_image fun a _ b _ h => hinj h]
  symm
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have hlt : j < i0 := mem_Iio.mp hj
    exact mem_range.mpr hlt
  · intro a _ b _ h
    exact Fin.ext h
  · intro r hr
    exact ⟨⟨r, (mem_range.mp hr).trans i0.isLt⟩, mem_Iio.mpr (mem_range.mp hr), rfl⟩
  · intro j _
    unfold colexSet
    rw [dite_eq_left_of_eq_true (eq_true j.isLt)]

end ColexLaw

end EarlyRows

namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### ρ_2: the chord row bound on the colex cylinders, the response offset and Chernoff's
bound (`carry/argument.md` lines 39 to 45, completeness.md Lemma 7.2) -/

section Packing

/-- The coefficient of logical digit `4 x.1 + x.2` in committed coordinate `p`. -/
def pc (x : Fin 32 × Fin 4) (p : Fin 128) : ℤ := packCoef x.1.val x.2.val p.val

/-- The logical digit `4 x.1 + x.2` of a cell. -/
def lg (l : Fin 128 → ℤ) (x : Fin 32 × Fin 4) : ℤ :=
  l ⟨4 * x.1.val + x.2.val, by have h1 := x.1.isLt; have h2 := x.2.isLt; omega⟩

theorem pack_eq (l : Fin 128 → ℤ) (p : Fin 128) : pack l p = ∑ x : Fin 32 × Fin 4, pc x p * lg l x := by
  unfold pack
  rw [Fintype.sum_prod_type]
  rfl

/-- The committed coordinates that read logical digit `4 t + j`, with their coefficients. -/
def cols (t j : ℕ) : List (ℕ × ℤ) :=
  if t < 16 then
    if j = 0 then [(t, 1)] else [(t + 16 * j, 1), (t + 128 - 16 * j, -1)]
  else
    if j = 0 then [(t + 48, 1)] else [(t + 48 + 16 * j, 1), (t + 48 - 16 * j, 1)]

theorem packCoef_cols (t j p : ℕ) :
    packCoef t j p = ((cols t j).map fun e => if p = e.1 then e.2 else 0).sum := by
  by_cases h1 : t < 16 <;> by_cases h2 : j = 0 <;>
    simp only [packCoef, cols, h1, h2, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  split_ifs <;> norm_num

theorem sum_cols (L : List (ℕ × ℤ)) (hL : ∀ e ∈ L, e.1 < 128) (f : ℕ → ℤ) :
    ∑ p : Fin 128, (L.map fun e => if p.val = e.1 then e.2 else 0).sum * f p.val =
      (L.map fun e => e.2 * f e.1).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he : e.1 < 128 := hL e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih fun e' he' => hL e' (List.mem_cons_of_mem _ he')]
    congr 1
    rw [sum_eq_single ⟨e.1, he⟩]
    · simp
    · intro p _ hp
      have : ¬ p.val = e.1 := fun h => hp (Fin.ext h)
      simp [this]
    · simp

/-- The sparse form of `PᵀP = diag(w)`, which the kernel checks. -/
theorem cols_gram : ∀ x y : Fin 32 × Fin 4,
    (∀ e ∈ cols x.1.val x.2.val, e.1 < 128) ∧
      ((cols x.1.val x.2.val).map fun e => e.2 * packCoef y.1.val y.2.val e.1).sum =
        if x = y then (if x.2.val = 0 then 1 else 2) else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)` with `w = 1, 2, 2, 2` on each group of four logical digits. -/
theorem pc_gram (x y : Fin 32 × Fin 4) :
    ∑ p : Fin 128, pc x p * pc y p = if x = y then (if x.2.val = 0 then 1 else 2) else 0 := by
  obtain ⟨h1, h2⟩ := cols_gram x y
  rw [← h2, ← sum_cols _ h1]
  refine sum_congr rfl fun p _ => ?_
  unfold pc
  rw [packCoef_cols]

/-- Every committed coordinate reads at most two logical digits, with coefficients `±1`. -/
theorem pc_abs : ∀ p : Fin 128, ∑ x : Fin 32 × Fin 4, |pc x p| ≤ 2 := by decide +kernel

theorem pc_weight : ∑ x : Fin 32 × Fin 4, (if x.2.val = 0 then (1 : ℤ) else 2) = 224 := by
  decide +kernel

theorem pack_sq_le {l : Fin 128 → ℤ} (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) (p : Fin 128) :
    pack l p ^ 2 ≤ 256 := by
  have habs : |pack l p| ≤ 16 := by
    rw [pack_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ x ∈ (univ : Finset (Fin 32 × Fin 4)), |pc x p * lg l x| ≤ |pc x p| * 8 := by
      intro x _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := hl ⟨4 * x.1.val + x.2.val, by have h1 := x.1.isLt; have h2 := x.2.isLt; omega⟩
      exact abs_le.mpr ⟨by unfold lg; omega, by unfold lg; omega⟩
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    have := pc_abs p
    omega
  have h2 := abs_le.mp habs
  nlinarith

theorem pack_energy_le {l : Fin 128 → ℤ} (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) :
    ∑ p, pack l p ^ 2 ≤ 14336 := by
  have h1 : ∑ p, pack l p ^ 2 =
      ∑ x : Fin 32 × Fin 4, (if x.2.val = 0 then (1 : ℤ) else 2) * lg l x ^ 2 := by
    calc ∑ p, pack l p ^ 2
        = ∑ p : Fin 128, ∑ x : Fin 32 × Fin 4, ∑ y : Fin 32 × Fin 4,
            pc x p * pc y p * (lg l x * lg l y) := by
          refine sum_congr rfl fun p _ => ?_
          rw [pack_eq, sq, sum_mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin 32 × Fin 4, ∑ y : Fin 32 × Fin 4,
            (∑ p : Fin 128, pc x p * pc y p) * (lg l x * lg l y) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => by rw [sum_mul]
      _ = _ := by
          refine sum_congr rfl fun x _ => ?_
          simp_rw [pc_gram, ite_mul, zero_mul]
          rw [sum_ite_eq]
          simp only [mem_univ, ↓reduceIte]
          rw [sq]
  rw [h1]
  have h2 : ∀ x ∈ (univ : Finset (Fin 32 × Fin 4)),
      (if x.2.val = 0 then (1 : ℤ) else 2) * lg l x ^ 2 ≤ (if x.2.val = 0 then (1 : ℤ) else 2) * 64 := by
    intro x _
    have := hl ⟨4 * x.1.val + x.2.val, by have h1 := x.1.isLt; have h2 := x.2.isLt; omega⟩
    have hsq : lg l x ^ 2 ≤ 64 := by unfold lg; nlinarith
    split_ifs <;> omega
  refine (sum_le_sum h2).trans ?_
  rw [← sum_mul, pc_weight]
  norm_num

end Packing

section Chord

/-- The chord of `x ↦ cosh (θ √x)` between `0` and `256`. -/
theorem cosh_chord (θ : ℝ) {v : ℝ} (hv : v ^ 2 ≤ 256) :
    Real.cosh (θ * v) ≤ 1 + v ^ 2 / 256 * (Real.cosh (16 * θ) - 1) := by
  set lam : ℝ := v ^ 2 / 256 with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one (by norm_num)]; exact hv
  have h1 := Real.hasSum_cosh (θ * v)
  have h2 := ((Real.hasSum_cosh (16 * θ)).mul_left lam).add
    ((Real.hasSum_cosh 0).mul_left (1 - lam))
  have hle := hasSum_le (fun n => ?_) h1 h2
  · rw [Real.cosh_zero] at hle
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h0 : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
      rw [h0, zero_div, mul_zero, add_zero, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have e : (θ * v) ^ (2 * n) = (16 * θ) ^ (2 * n) * lam ^ n := by
        rw [hlam, pow_mul, pow_mul, ← mul_pow]
        congr 1
        ring
      rw [e, mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0 hl1 (by omega)) ?_
      rw [pow_mul]
      positivity

end Chord

section Cylinder

/-- The chord row bound on one cylinder (`carry/argument.md` lines 41 to 43): the signs are
integrated, Maclaurin's inequality averages over the free positions, and the chord bounds each
entry. -/
theorem cyl_le (θ : ℝ) (v : Fin 128 → ℝ) (hv : ∀ i, v i ^ 2 ≤ 256) (hV : ∑ i, v i ^ 2 ≤ 14336)
    {fix U : Finset (Fin 128)} (hd : Disjoint fix U) (k : ℕ) :
    ∑ B ∈ U.powersetCard k, ∏ i ∈ fix ∪ B, Real.cosh (θ * v i) ≤
      ((#U).choose k : ℝ) * Real.cosh (16 * θ) ^ #fix *
        (1 + min 1 (56 / (#U : ℝ)) * (Real.cosh (16 * θ) - 1)) ^ k := by
  set c := Real.cosh (16 * θ) with hc
  have hc1 : 1 ≤ c := Real.one_le_cosh _
  have hx0 : ∀ i, 0 ≤ Real.cosh (θ * v i) := fun i => (Real.cosh_pos _).le
  have hxc : ∀ i, Real.cosh (θ * v i) ≤ c := by
    intro i
    rw [hc, Real.cosh_le_cosh, abs_mul, abs_mul, mul_comm |(16 : ℝ)|]
    have h16 : |v i| ≤ 16 := abs_le_of_sq_le_sq (by norm_num; exact hv i) (by norm_num)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    exact mul_le_mul_of_nonneg_left h16 (abs_nonneg _)
  refine (TopRows.cyl_sum_le hx0 hd k).trans ?_
  have hfix : ∏ i ∈ fix, Real.cosh (θ * v i) ≤ c ^ #fix := by
    calc ∏ i ∈ fix, Real.cosh (θ * v i) ≤ ∏ _i ∈ fix, c :=
          Finset.prod_le_prod₀ (fun i _ => hx0 i) fun i _ => hxc i
      _ = c ^ #fix := prod_const _
  have hmean0 : 0 ≤ (∑ i ∈ U, Real.cosh (θ * v i)) / #U :=
    div_nonneg (sum_nonneg fun i _ => hx0 i) (Nat.cast_nonneg _)
  have hmean : (∑ i ∈ U, Real.cosh (θ * v i)) / #U ≤ 1 + min 1 (56 / (#U : ℝ)) * (c - 1) := by
    rcases Nat.eq_zero_or_pos #U with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, div_zero]
      rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    · have hn : (0 : ℝ) < #U := by exact_mod_cast hpos
      set S : ℝ := ∑ i ∈ U, v i ^ 2 / 256 with hS
      have hS1 : S ≤ #U := by
        have : S ≤ ∑ _i ∈ U, (1 : ℝ) :=
          sum_le_sum fun i _ => by rw [div_le_one (by norm_num)]; exact hv i
        simpa using this
      have hS2 : S ≤ 56 := by
        rw [hS, ← sum_div, div_le_iff₀ (by norm_num)]
        refine le_trans ?_ (hV.trans (by norm_num))
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
      have hsum : ∑ i ∈ U, Real.cosh (θ * v i) ≤ #U + S * (c - 1) := by
        have : ∑ i ∈ U, Real.cosh (θ * v i) ≤ ∑ i ∈ U, (1 + v i ^ 2 / 256 * (c - 1)) :=
          sum_le_sum fun i _ => cosh_chord θ (hv i)
        refine this.trans (le_of_eq ?_)
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul]
      have hmin : S / #U ≤ min 1 (56 / (#U : ℝ)) :=
        le_min ((div_le_one hn).mpr hS1) (div_le_div_of_nonneg_right hS2 hn.le)
      calc (∑ i ∈ U, Real.cosh (θ * v i)) / #U ≤ (#U + S * (c - 1)) / #U :=
            div_le_div_of_nonneg_right hsum hn.le
        _ = 1 + S / #U * (c - 1) := by field_simp
        _ ≤ 1 + min 1 (56 / (#U : ℝ)) * (c - 1) := by
            have := mul_le_mul_of_nonneg_right hmin (by linarith : 0 ≤ c - 1)
            linarith
  calc (∏ i ∈ fix, Real.cosh (θ * v i)) *
        (((#U).choose k : ℝ) * ((∑ i ∈ U, Real.cosh (θ * v i)) / #U) ^ k)
      ≤ c ^ #fix * (((#U).choose k : ℝ) * (1 + min 1 (56 / (#U : ℝ)) * (c - 1)) ^ k) :=
        mul_le_mul hfix
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmean0 hmean k) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hmean0 k)) (by positivity)
    _ = _ := by ring

end Cylinder

section MaskRow

/-- The L2 row bound as a function of `c = cosh (16 θ)`: the mixture over the colex cylinders
of `c^(31-k) (1 + min(1, 56/n)(c - 1))^k`. -/
def rowM (c : ℝ) : ℝ :=
  (astarL.map fun m => (chooseN m.val (kkL m) : ℝ) * c ^ (31 - kkL m) *
    (1 + ((pfree m.val : ℚ) : ℝ) * (c - 1)) ^ kkL m).sum / 2 ^ 98

theorem rowM_cast (c : ℚ) : rowM (c : ℝ) = ((rowQ c : ℚ) : ℝ) := by
  unfold rowM rowQ
  rw [Rat.cast_div, Rat.cast_list_sum, List.map_map]
  refine congrArg₂ (· / ·) (congrArg List.sum (List.map_congr_left fun m _ => ?_)) (by norm_num)
  simp only [Function.comp_apply]
  push_cast
  rfl

theorem min_nonneg' (m : Fin 128) : (0 : ℝ) ≤ ((pfree m.val : ℚ) : ℝ) := by
  exact_mod_cast pfree_nonneg m.val

theorem min_le_pfree (a : ℕ) : min 1 (56 / (a : ℝ)) ≤ ((pfree a : ℚ) : ℝ) := by
  unfold pfree
  split_ifs
  · exact (min_le_left _ _).trans (by norm_num)
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    push_cast
    rfl

theorem rowM_nonneg {c : ℝ} (h : 1 ≤ c) : 0 ≤ rowM c := by
  unfold rowM
  refine div_nonneg (List.sum_nonneg fun x hx => ?_) (by positivity)
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  have h1 := min_nonneg' m
  have h2 : 0 ≤ c - 1 := by linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg h1 h2)) _)

theorem rowM_mono {c c' : ℝ} (h1 : 1 ≤ c) (h : c ≤ c') : rowM c ≤ rowM c' := by
  unfold rowM
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun m _ => ?_) (by positivity)
  have hp := min_nonneg' m
  have h2 : 0 ≤ c - 1 := by linarith
  have h3 : 1 + ((pfree m.val : ℚ) : ℝ) * (c - 1) ≤ 1 + ((pfree m.val : ℚ) : ℝ) * (c' - 1) := by
    have := mul_le_mul_of_nonneg_left (by linarith : c - 1 ≤ c' - 1) hp
    linarith
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hp h2)) h3 _)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hp h2)) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))

/-- `astarL` as a set. -/
def astar : Finset (Fin 128) := astarL.toFinset

theorem astar_card : #astar = 31 := by
  rw [astar, List.toFinset_card_of_nodup astarL_nodup, astarL_length]

theorem astar_kk (m : Fin 128) : #(astar.filter (· ≤ m)) = kkL m := by
  unfold kkL astar
  rw [← List.toFinset_card_of_nodup (astarL_nodup.filter _)]
  congr 1
  ext x
  simp

theorem sum_astar {M : Type*} [AddCommMonoid M] (F : Fin 128 → M) :
    ∑ m ∈ astar, F m = (astarL.map F).sum :=
  List.sum_toFinset F astarL_nodup

/-- The first `2^98` colex ranks are the supports below `astar`. -/
theorem astar_below : #(below 31 astar) = 2 ^ 98 := by
  rw [card_below astar_card, sum_astar, ← astarL_count]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rw [chooseN_eq, astar_kk]

/-- **The L2 row bound** (`carry/argument.md` line 39 to 45; cited in completeness.md Lemma 7.2):
one mask of the colex law of the first `2^98` ranks with fair signs, against a packed cell with
entries of square at most 256 and energy at most 14336. -/
theorem mask31_row (N : ℕ) (hN : N = 2 ^ 98 * 2 ^ 31) (t : Fin 128 → ℝ) (ht : ∀ i, t i ^ 2 ≤ 256)
    (hT : ∑ i, t i ^ 2 ≤ 14336) (θ : ℝ) :
    uE (Fin N) (fun c => Real.exp (θ * ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t i)) ≤
      rowM (Real.cosh (16 * θ)) := by
  have hE := uE_cand_eq N 98 31 hN
    (fun c : Fin N => Real.exp (θ * ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t i))
    (fun ρ σ => Real.exp (∑ i, ((signedMask (colexSet 128 31 ρ) σ i : ℤ) : ℝ) * (θ * t i)))
    (fun c => by
      rw [mul_sum]
      refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
      rw [mask31]
      ring)
  rw [hE]
  have h2 : ∀ ρ ∈ range (2 ^ 98),
      (∑ σ ∈ range (2 ^ 31),
        Real.exp (∑ i, ((signedMask (colexSet 128 31 ρ) σ i : ℤ) : ℝ) * (θ * t i))) / 2 ^ 31 =
      ∏ i ∈ colexSet 128 31 ρ, Real.cosh (θ * t i) :=
    fun ρ _ => sign_avg _ 31 (card_colexSet_le _ _ _) _
  rw [sum_congr rfl h2, ← astar_below,
    sum_colexSet astar_card fun A : Finset (Fin 128) => ∏ i ∈ A, Real.cosh (θ * t i),
    sum_below astar_card, sum_astar]
  unfold rowM
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun m _ => ?_) (by positivity)
  have hdis : Disjoint (astar.filter (m < ·)) (freeOf m) := by
    rw [disjoint_left]
    intro x hx hx'
    have h3 : m < x := (mem_filter.mp hx).2
    have h4 : x.val < m.val := (mem_filter.mp hx').2
    exact lt_asymm h3 h4
  have h := cyl_le θ t ht hT hdis #(astar.filter (· ≤ m))
  have hfix : #(astar.filter (m < ·)) = 31 - kkL m := by
    have := card_fix_add astar_card m
    rw [astar_kk] at this
    omega
  rw [card_freeOf, astar_kk, hfix] at h
  rw [chooseN_eq]
  have hc1 : 0 ≤ Real.cosh (16 * θ) - 1 := by linarith [Real.one_le_cosh (16 * θ)]
  have hmin : (0 : ℝ) ≤ min 1 (56 / (m.val : ℝ)) :=
    le_min zero_le_one (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hstep : 1 + min 1 (56 / (m.val : ℝ)) * (Real.cosh (16 * θ) - 1) ≤
      1 + ((pfree m.val : ℚ) : ℝ) * (Real.cosh (16 * θ) - 1) := by
    have := mul_le_mul_of_nonneg_right (min_le_pfree m.val) hc1
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hmin hc1)) hstep _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.cosh_pos _).le _)))

end MaskRow

section Fold2

theorem cells2_range (s : S2) (n : ℕ) (j : Fin 128) : -8 ≤ cells2 s n j ∧ cells2 s n j ≤ 7 := by
  unfold cells2
  split_ifs with h
  · have := (s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).isLt
    omega
  · norm_num

/-- The packed cell that block `r` contributes to position `p`, as the mask sees it at
coefficient `k`. -/
def t2 (s : S2) (p : Fin 1024) (k : Fin 128) (r : Fin 30) (i : Fin 128) : ℝ :=
  ((tw (pack (cells2 s (r.val * 1024 + p.val))) k i : ℤ) : ℝ)

/-- The contribution of block `r` to coordinate `(p, k)` of the L2 response. -/
def X2 (s : S2) (p : Fin 1024) (k : Fin 128) (r : Fin 30) (c : Fin (2 ^ 129)) : ℝ :=
  ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t2 s p k r i

/-- Coordinate `(p, k)` of the L2 response `z_2` as a function of the masks. -/
def zm (s : S2) (p : Fin 1024) (k : Fin 128) (m : Fin 30 → Fin (2 ^ 129)) : ℝ :=
  ((foldZ (fun r => mask31 (m r).val) (cells2 s) p k : ℤ) : ℝ)

theorem zm_eq (s : S2) (m : Fin 30 → Fin (2 ^ 129)) (p : Fin 1024) (k : Fin 128) :
    zm s p k m = ∑ r, X2 s p k r (m r) := by
  unfold zm foldZ X2 t2
  push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [negMul_eq]
  push_cast
  rfl

theorem X2_mgf (s : S2) (p : Fin 1024) (k : Fin 128) (r : Fin 30) (θ : ℝ) :
    uE (Fin (2 ^ 129)) (fun c => Real.exp (θ * X2 s p k r c)) ≤ rowM (Real.cosh (16 * θ)) := by
  refine mask31_row (2 ^ 129) (by norm_num) (t2 s p k r) (fun i => ?_) ?_ θ
  · unfold t2
    exact_mod_cast tw_sq_le _ k i (pack_sq_le (cells2_range s _))
  · unfold t2
    rw [sum_tw _ k (fun x => (x : ℝ) ^ 2) fun x => by push_cast; ring]
    exact_mod_cast pack_energy_le (cells2_range s (r.val * 1024 + p.val))

theorem zm_mgf (s : S2) (p : Fin 1024) (k : Fin 128) (θ : ℝ) :
    uE (Fin 30 → Fin (2 ^ 129)) (fun m => Real.exp (θ * zm s p k m)) ≤
      rowM (Real.cosh (16 * θ)) ^ 30 := by
  have h1 : (fun m : Fin 30 → Fin (2 ^ 129) => Real.exp (θ * zm s p k m)) =
      fun m => ∏ r, Real.exp (θ * X2 s p k r (m r)) := by
    funext m
    rw [zm_eq, mul_sum, Real.exp_sum]
  rw [h1, uE_pi fun r c => Real.exp (θ * X2 s p k r c)]
  refine (Finset.prod_le_prod₀ (fun r _ => uE_nonneg fun c => (Real.exp_pos _).le)
    fun r _ => X2_mgf s p k r θ).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]

theorem off_mean (p : Fin 1024) (k : Fin 128) (g : ℕ → ℝ) :
    uE (Fin 1024 → Fin 128 → Fin 256) (fun o => g (o p k).val) = (∑ x ∈ range 256, g x) / 256 := by
  rw [uE_eval p fun row : Fin 128 → Fin 256 => g (row k).val,
    uE_eval k fun u : Fin 256 => g u.val, uE_fin 256 g]
  norm_num

/-- The mean over one L2 attempt of a function of the response coordinate `(p, k)` times a
function of its offset byte factors: the masks and the offset are independent. -/
theorem coord_mean (s : S2) (p : Fin 1024) (k : Fin 128) (θ : ℝ) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    uE (At 2) (fun a => Real.exp (θ * zm s p k a.1) * g (a.2 p k).val) ≤
      rowM (Real.cosh (16 * θ)) ^ 30 * ((∑ x ∈ range 256, g x) / 256) := by
  have hprod := uE_prod (α := Fin 30 → Fin (2 ^ 129)) (β := Fin 1024 → Fin 128 → Fin 256)
    (fun m => Real.exp (θ * zm s p k m)) (fun o => g (o p k).val)
  refine (le_of_eq hprod).trans ?_
  rw [off_mean]
  exact mul_le_mul_of_nonneg_right (zm_mgf s p k θ)
    (div_nonneg (sum_nonneg fun x _ => hg x) (by norm_num))

/-- `(1/256) Σ_{j<256} exp (-θ (n0 + j))`: the offset average times the Chernoff threshold
factor. -/
def tailR (θ : ℝ) (n0 : ℕ) : ℝ := (∑ j ∈ range 256, Real.exp (-(θ * ((n0 + j : ℕ) : ℝ)))) / 256

theorem y2_cast (s : S2) (a : At 2) (p : Fin 1024) (k : Fin 128) :
    ((y2 s a p k : ℤ) : ℝ) = zm s p k a.1 + ((a.2 p k).val : ℝ) - 136 := by
  unfold y2 zm
  push_cast
  ring

/-- The offset factor of the upper tail at offset byte `x`. -/
def gU (θ : ℝ) (x : ℕ) : ℝ := Real.exp (-(θ * ((1793 + (256 - 1 - x) : ℕ) : ℝ)))

/-- The offset factor of the lower tail at offset byte `x`. -/
def gD (θ : ℝ) (x : ℕ) : ℝ := Real.exp (-(θ * ((2049 + x : ℕ) : ℝ)))

/-- The upper tail of one coordinate of `y_2`. -/
theorem coord_upper (s : S2) (p : Fin 1024) (k : Fin 128) {θ : ℝ} (hθ : 0 ≤ θ) :
    uPr (At 2) (fun a => 1912 ≤ y2 s a p k) ≤ rowM (Real.cosh (16 * θ)) ^ 30 * tailR θ 1793 := by
  have hmk : ∀ a : At 2, 1912 ≤ y2 s a p k →
      1 ≤ Real.exp (θ * zm s p k a.1) * gU θ (a.2 p k).val := by
    intro a ha
    have hy : (1912 : ℝ) ≤ ((y2 s a p k : ℤ) : ℝ) := by exact_mod_cast ha
    rw [y2_cast] at hy
    have hlt := (a.2 p k).isLt
    have hsub : ((1793 + (256 - 1 - (a.2 p k).val) : ℕ) : ℝ) = 2048 - ((a.2 p k).val : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    unfold gU
    rw [hsub, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  have h1 := uPr_le_uE (α := At 2) (A := fun a => 1912 ≤ y2 s a p k)
    (f := fun a => Real.exp (θ * zm s p k a.1) * gU θ (a.2 p k).val)
    (fun a => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hmk
  have h2 := coord_mean s p k θ (gU θ) fun x => (Real.exp_pos _).le
  have h3 : (∑ x ∈ range 256, gU θ x) / 256 = tailR θ 1793 :=
    congrArg (· / (256 : ℝ))
      (sum_range_reflect (fun j => Real.exp (-(θ * ((1793 + j : ℕ) : ℝ)))) 256)
  rw [h3] at h2
  exact h1.trans h2

/-- The lower tail of one coordinate of `y_2`. -/
theorem coord_lower (s : S2) (p : Fin 1024) (k : Fin 128) {θ : ℝ} (hθ : 0 ≤ θ) :
    uPr (At 2) (fun a => y2 s a p k ≤ -2185) ≤ rowM (Real.cosh (16 * θ)) ^ 30 * tailR θ 2049 := by
  have hmk : ∀ a : At 2, y2 s a p k ≤ -2185 →
      1 ≤ Real.exp (-θ * zm s p k a.1) * gD θ (a.2 p k).val := by
    intro a ha
    have hy : ((y2 s a p k : ℤ) : ℝ) ≤ -2185 := by exact_mod_cast ha
    rw [y2_cast] at hy
    unfold gD
    rw [← Real.exp_add]
    apply Real.one_le_exp
    push_cast
    nlinarith
  have h1 := uPr_le_uE (α := At 2) (A := fun a => y2 s a p k ≤ -2185)
    (f := fun a => Real.exp (-θ * zm s p k a.1) * gD θ (a.2 p k).val)
    (fun a => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hmk
  have h2 := coord_mean s p k (-θ) (gD θ) fun x => (Real.exp_pos _).le
  rw [mul_neg, Real.cosh_neg] at h2
  exact h1.trans h2

/-- **ρ_2 before the numerics**, for any Chernoff parameters. -/
theorem row2_exp (s : S2) {θu θd : ℝ} (hu : 0 ≤ θu) (hd : 0 ≤ θd) :
    uPr (At 2) (fun a => ¬ ok2 s a) ≤
      131072 * (rowM (Real.cosh (16 * θu)) ^ 30 * tailR θu 1793 +
        rowM (Real.cosh (16 * θd)) ^ 30 * tailR θd 2049) := by
  have hcov : ∀ a : At 2, ¬ ok2 s a → ∃ pk : Fin 1024 × Fin 128,
      1912 ≤ y2 s a pk.1 pk.2 ∨ y2 s a pk.1 pk.2 ≤ -2185 := by
    intro a ha
    simp only [ok2, InRange, not_forall] at ha
    obtain ⟨p, k, h⟩ := ha
    refine ⟨(p, k), ?_⟩
    show 1912 ≤ y2 s a p k ∨ y2 s a p k ≤ -2185
    by_cases h1 : -2184 ≤ y2 s a p k
    · left
      have h2 : ¬ y2 s a p k ≤ 1911 := fun h' => h ⟨h1, h'⟩
      omega
    · right
      omega
  refine (uPr_mono hcov).trans ((uPr_exists_le _).trans ?_)
  have hterm : ∀ pk : Fin 1024 × Fin 128,
      uPr (At 2) (fun a => 1912 ≤ y2 s a pk.1 pk.2 ∨ y2 s a pk.1 pk.2 ≤ -2185) ≤
        rowM (Real.cosh (16 * θu)) ^ 30 * tailR θu 1793 +
          rowM (Real.cosh (16 * θd)) ^ 30 * tailR θd 2049 := fun pk =>
    (uPr_or_le _ _).trans (add_le_add (coord_upper s pk.1 pk.2 hu) (coord_lower s pk.1 pk.2 hd))
  refine (sum_le_sum fun pk _ => hterm pk).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have hcard : ((1024 * 128 : ℕ) : ℝ) = 131072 := by norm_num
  rw [hcard]

theorem tailR_nonneg (θ : ℝ) (n0 : ℕ) : 0 ≤ tailR θ n0 :=
  div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)

theorem tailR_le {θ : ℚ} (n0 : ℕ) (hθ : 0 < θ) (h64 : 256 * θ ≤ 64) (hX : 1 < expLo θ) :
    tailR (θ : ℝ) n0 ≤ ((tailQ θ n0 : ℚ) : ℝ) := by
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  set x := Real.exp (-(θ : ℝ)) with hx
  have hx1 : x < 1 := by
    rw [hx, Real.exp_lt_one_iff]
    linarith
  have hsum : ∑ j ∈ range 256, Real.exp (-((θ : ℝ) * ((n0 + j : ℕ) : ℝ))) =
      Real.exp (-((θ * n0 : ℚ) : ℝ)) * ((1 - x ^ 256) / (1 - x)) := by
    have h1 : ∀ j ∈ range 256, Real.exp (-((θ : ℝ) * ((n0 + j : ℕ) : ℝ))) =
        Real.exp (-((θ * n0 : ℚ) : ℝ)) * x ^ j := by
      intro j _
      rw [hx, ← Real.exp_nat_mul, ← Real.exp_add]
      refine congrArg Real.exp ?_
      push_cast
      ring
    rw [sum_congr rfl h1, ← mul_sum, geom_sum_eq hx1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hA := exp_neg_le (x := θ * n0) (mul_nonneg hθ.le (Nat.cast_nonneg _))
  have hL := le_exp_neg (x := 256 * θ) (by positivity) h64
  have hXq := exp_neg_le (x := θ) hθ.le
  have hx256 : x ^ 256 = Real.exp (-((256 * θ : ℚ) : ℝ)) := by
    rw [hx, ← Real.exp_nat_mul]
    refine congrArg Real.exp ?_
    push_cast
    ring
  have hXlt : ((1 / expLo θ : ℚ) : ℝ) < 1 := by
    have h1 : (1 : ℝ) < (expLo θ : ℝ) := by exact_mod_cast hX
    push_cast
    rw [div_lt_one (by linarith)]
    exact h1
  rw [← hx256] at hL
  rw [← hx] at hXq
  have hcast : ((tailQ θ n0 : ℚ) : ℝ) = ((1 / expLo (θ * n0) : ℚ) : ℝ) *
      ((1 - ((1 / expHi (256 * θ) : ℚ) : ℝ)) / (1 - ((1 / expLo θ : ℚ) : ℝ))) / 256 := by
    unfold tailQ
    push_cast
    ring
  have hx256le : x ^ 256 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hx1.le
  unfold tailR
  rw [hsum, hcast]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul hA ?_ ?_ ((Real.exp_pos _).le.trans hA)
  · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_nonneg (by linarith) (by linarith)

theorem rowM_le {θ : ℚ} (h0 : 0 ≤ θ) (h1 : 16 * θ ≤ 64) :
    rowM (Real.cosh (16 * (θ : ℝ))) ≤ ((rowQ (coshU (16 * θ)) : ℚ) : ℝ) := by
  have h := cosh_le_coshU (x := 16 * θ) (by positivity) h1
  push_cast at h
  rw [← rowM_cast]
  exact rowM_mono (Real.one_le_cosh _) h

/-- **Row ρ_2** (completeness.md Lemma 7.2). -/
theorem row2 : Row2 0.008561429385 := by
  intro s
  obtain ⟨hXu, hXd, hc⟩ := cert2
  refine (row2_exp s (θu := ((7 / 400 : ℚ) : ℝ)) (θd := ((39 / 2000 : ℚ) : ℝ))
    (by norm_num) (by norm_num)).trans ?_
  have hru := rowM_le (θ := 7 / 400) (by norm_num) (by norm_num)
  have hrd := rowM_le (θ := 39 / 2000) (by norm_num) (by norm_num)
  have htu := tailR_le (θ := 7 / 400) 1793 (by norm_num) (by norm_num) hXu
  have htd := tailR_le (θ := 39 / 2000) 2049 (by norm_num) (by norm_num) hXd
  have h0u := rowM_nonneg (Real.one_le_cosh (16 * ((7 / 400 : ℚ) : ℝ)))
  have h0d := rowM_nonneg (Real.one_le_cosh (16 * ((39 / 2000 : ℚ) : ℝ)))
  have e1 := mul_le_mul (pow_le_pow_left₀ h0u hru 30) htu (tailR_nonneg _ _)
    (pow_nonneg (h0u.trans hru) 30)
  have e2 := mul_le_mul (pow_le_pow_left₀ h0d hrd 30) htd (tailR_nonneg _ _)
    (pow_nonneg (h0d.trans hrd) 30)
  have hcR : ((131072 * (rowQ (coshU (16 * (7 / 400))) ^ 30 * tailQ (7 / 400) 1793 +
      rowQ (coshU (16 * (39 / 2000))) ^ 30 * tailQ (39 / 2000) 2049) : ℚ) : ℝ) ≤
      ((1712285877 / (2 * 10 ^ 11) : ℚ) : ℝ) := by exact_mod_cast hc
  push_cast at hcR
  norm_num at hcR ⊢
  linarith

end Fold2

end EarlyRows

end

#print axioms EarlyRows.row0
#print axioms EarlyRows.row1
#print axioms EarlyRows.row2
#print axioms EarlyRows.row0_exp
#print axioms EarlyRows.row1_exp
#print axioms EarlyRows.row2_exp
#print axioms EarlyRows.mask31_row
#print axioms EarlyRows.sum_below
#print axioms EarlyRows.sum_colexSet
#print axioms EarlyRows.astar_below
#print axioms EarlyRows.cert0
#print axioms EarlyRows.cert1
#print axioms EarlyRows.cert2
