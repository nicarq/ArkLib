import EarlyColex

open Finset EarlyRows

namespace AkitaOriginal.Stock

private theorem slot_lt {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : slot s i < #s :=
  card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl _ (mem_filter.mp (h hi)).2⟩

private theorem slot_strict {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hij : i < j) :
    slot s i < slot s j := by
  refine card_lt_card ⟨fun _ h => ?_, fun h => ?_⟩
  · obtain ⟨ha, hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha, hb.trans hij⟩
  · exact lt_irrefl i (mem_filter.mp (h (mem_filter.mpr ⟨hi, hij⟩))).2

private theorem slot_inj {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (h : slot s i = slot s j) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact absurd h (slot_strict hi hlt).ne
  · exact he
  · exact absurd h (slot_strict hj hgt).ne'

private def gap (s : Finset ℕ) (i : Fin 64) := i.val - slot s i.val

private theorem gap_slot (s : Finset ℕ) (i : Fin 64) :
    gap s i = slot (range 64 \ s) i.val := by
  have h : ((range 64 \ s).filter (· < i.val)) = range i.val \ (s.filter (· < i.val)) := by
    ext a
    simp only [mem_filter, mem_sdiff, mem_range]
    by_cases ha : a ∈ s <;> simp [ha]; omega
  unfold gap slot
  rw [h, card_sdiff_of_subset, card_range]
  exact fun _ ha => mem_range.mpr (mem_filter.mp ha).2

private theorem gap_inj {s : Finset ℕ} {i j : Fin 64} (hi : i.val ∉ s) (hj : j.val ∉ s)
    (h : gap s i = gap s j) : i = j := by
  rw [gap_slot, gap_slot] at h
  exact Fin.ext (slot_inj (mem_sdiff.mpr ⟨mem_range.mpr i.isLt, hi⟩)
    (mem_sdiff.mpr ⟨mem_range.mpr j.isLt, hj⟩) h)

private theorem signBlock (S : Finset (Fin 64)) (g : Fin 64 → ℕ) (w : Fin 64 → ℝ)
    (m : ℕ) (hm : ∀ i ∈ S, g i < m)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, g i = g j → i = j)
    (V : ℝ) (hv : 0 ≤ V) (hw : ∀ i, w i ^ 2 ≤ V) :
    ∃ β : ℕ → ℝ, (∀ a : ℕ → ℝ, ∑ i ∈ S, a (g i) * w i = ∑ j ∈ range m, a j * β j) ∧
      ∑ j ∈ range m, β j ^ 2 ≤ m * V := by
  let β := fun j => ∑ i ∈ S.filter (fun i => g i = j), w i
  refine ⟨β, fun a => ?_, ?_⟩
  · have hmaps : ∀ i ∈ S, g i ∈ range m := fun i hi => mem_range.mpr (hm i hi)
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun j _ => ?_
    unfold β
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  · have h : ∑ j ∈ range m, β j ^ 2 ≤ ∑ _j ∈ range m, V := by
      refine sum_le_sum fun j _ => ?_
      rcases (S.filter fun i => g i = j).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · simpa [β, he] using hv
      · have he : (S.filter fun i => g i = j) = {i} := by
          refine eq_singleton_iff_unique_mem.mpr ⟨hi, fun k hk => ?_⟩
          obtain ⟨hiS, hij⟩ := mem_filter.mp hi
          obtain ⟨hkS, hkj⟩ := mem_filter.mp hk
          exact hinj k hkS i hiS (hkj.trans hij.symm)
        simpa [β, he] using hw i
    simpa only [sum_const, card_range, nsmul_eq_mul] using h

private theorem sign_cast (r j : ℕ) (hj : j < 41) :
    ((sign r j : ℤ) : ℝ) = sb (r % 2 ^ 41) j := by
  unfold sb
  rw [Nat.testBit_mod_two_pow]
  simp [sign, hj, apply_ite Int.cast]

private def rootValue (A B : Finset ℕ) (t : Fin 64 → ℝ) (θ : ℝ) (σ : ℕ) : ℝ :=
  (∑ i ∈ univ.filter (fun i : Fin 64 => i.val ∈ A), sb σ (slot A i.val) * (θ * t i)) +
  (∑ i ∈ univ.filter (fun i : Fin 64 => i.val ∉ A ∧ gap A i ∈ B),
    sb σ (31 + slot B (gap A i)) * (2 * θ * t i))

private theorem rootValue_eq (A B : Finset ℕ) (hA : #A = 31) (hB : #B = 10)
    (t : Fin 64 → ℝ) (θ : ℝ) (r : ℕ) :
    θ * (∑ i : Fin 64, ((if i.val ∈ A then sign r (slot A i.val)
      else if gap A i ∈ B then 2 * sign r (31 + slot B (gap A i)) else 0 : ℤ) : ℝ) * t i) =
      rootValue A B t θ (r % 2 ^ 41) := by
  rw [rootValue, sum_filter, sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ A
  · have h := slot_lt hi
    simp only [hi, ↓reduceIte, not_true, false_and, add_zero]
    rw [sign_cast _ _ (by omega)]
    ring
  · by_cases hj : gap A i ∈ B
    · have h := slot_lt hj
      simp only [hi, hj, ↓reduceIte, not_false_eq_true, and_self, zero_add, Int.cast_mul,
        Int.cast_ofNat]
      rw [sign_cast _ _ (by omega)]
      ring
    · simp [hi, hj]

private theorem rootValue_mgf (A B : Finset ℕ) (hA : #A = 31) (hB : #B = 10)
    (t : Fin 64 → ℝ) (ht : ∀ i, t i ^ 2 ≤ 4096) (θ : ℝ) :
    (∑ σ ∈ range (2 ^ 41), Real.exp (rootValue A B t θ σ)) / 2 ^ 41 ≤
      Real.exp (θ ^ 2 * (71 * 4096) / 2) := by
  obtain ⟨u, hu, hu'⟩ := signBlock (univ.filter (fun i : Fin 64 => i.val ∈ A))
    (fun i => slot A i.val) (fun i => θ * t i) 31
    (fun _ hi => (slot_lt (mem_filter.mp hi).2).trans_eq hA)
    (fun _ hi _ hj h => Fin.ext (slot_inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 h))
    (θ ^ 2 * 4096) (by positivity) (fun i => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg _))
  obtain ⟨v, hv, hv'⟩ := signBlock
    (univ.filter (fun i : Fin 64 => i.val ∉ A ∧ gap A i ∈ B))
    (fun i => slot B (gap A i)) (fun i => 2 * θ * t i) 10
    (fun _ hi => (slot_lt (mem_filter.mp hi).2.2).trans_eq hB)
    (fun _ hi _ hj h => gap_inj (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
      (slot_inj (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2 h))
    ((2 * θ) ^ 2 * 4096) (by positivity) (fun i => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg _))
  let β : ℕ → ℝ := fun j => if j < 31 then u j else v (j - 31)
  have splitSum (a : ℕ → ℝ) :
      ∑ j ∈ range 41, a j * β j =
        ∑ j ∈ range 31, a j * u j + ∑ j ∈ range 10, a (31 + j) * v j := by
    rw [show 41 = 31 + 10 by rfl, sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j hj => by simp [β, mem_range.mp hj]
    · exact sum_congr rfl fun j _ => by simp [β]
  have he (σ : ℕ) : rootValue A B t θ σ = ∑ j ∈ range 41, sb σ j * β j := by
    rw [rootValue, splitSum, hu (sb σ), hv (fun j => sb σ (31 + j))]
  simp_rw [he]
  rw [sum_bits, mul_div_cancel_left₀ _ (by positivity)]
  refine (prod_cosh_le_exp _ _).trans (Real.exp_le_exp.mpr ?_)
  have hsq : ∑ j ∈ range 41, β j ^ 2 =
      ∑ j ∈ range 31, u j ^ 2 + ∑ j ∈ range 10, v j ^ 2 := by
    rw [show 41 = 31 + 10 by rfl, sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j hj => by simp [β, mem_range.mp hj]
    · exact sum_congr rfl fun j _ => by simp [β]
  rw [hsq]
  push_cast at hu' hv'
  linarith

private theorem average_const (w : ℕ) (x : ℝ) :
    (∑ _ρ ∈ range (2 ^ w), x) / 2 ^ w = x := by
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

theorem root_mgf (t : Fin 64 → ℝ) (ht : ∀ i, t i ^ 2 ≤ 4096) (θ : ℝ) :
    EarlyRows.uE (Fin (2 ^ 128))
      (fun c => Real.exp (θ * ∑ i : Fin 64, ((rootMask c.val i.val : ℤ) : ℝ) * t i)) ≤
      Real.exp (θ ^ 2 * (71 * 4096) / 2) := by
  let A := fun ρ => unrank 64 31 (ρ % Nat.choose 64 31)
  let B := fun ρ => unrank 33 10 (ρ / Nat.choose 64 31)
  have hp : 0 < Nat.choose 64 31 := Nat.choose_pos (by decide)
  have hA (ρ) : #(A ρ) = 31 := (unrank_spec (Nat.mod_lt ρ hp)).1
  have hB (ρ) (hr : ρ < 2 ^ 87) : #(B ρ) = 10 := by
    have h : ρ / Nat.choose 64 31 < Nat.choose 33 10 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (hr.trans_le (by decide +kernel))
    exact (unrank_spec h).1
  have he := uE_cand_eq (2 ^ 128) 87 41 (by norm_num)
    (fun c => Real.exp (θ * ∑ i : Fin 64, ((rootMask c.val i.val : ℤ) : ℝ) * t i))
    (fun ρ σ => Real.exp (rootValue (A ρ) (B ρ) t θ σ)) (fun c => by
      have hr : c.val / 2 ^ 41 < 2 ^ 87 := by omega
      exact congrArg Real.exp (rootValue_eq _ _ (hA _) (hB _ hr) t θ c.val))
  rw [he]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun ρ hρ =>
    rootValue_mgf _ _ (hA ρ) (hB ρ (mem_range.mp hρ)) t ht θ) (by positivity)).trans
    (le_of_eq (average_const 87 _))

end AkitaOriginal.Stock
