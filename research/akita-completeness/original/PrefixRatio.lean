import Avoidance
import Mathlib.Tactic.Linarith

open Finset
noncomputable section

namespace AkitaOriginal.PrefixRatio

def polynomial (F : Finset (Finset ℕ)) (x : ℕ → ℝ) : ℝ :=
  ∑ s ∈ F, ∏ i ∈ s, (1 + x i)

def upper (D : Finset ℕ) (p x : ℕ → ℝ) (K : ℝ) : ℝ :=
  K * ∏ i ∈ D, (1 + p i * x i)

def vertex (B : ℝ) (s : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ s then B else 0

theorem chord (s : Finset ℕ) (p x : ℕ → ℝ) (B : ℝ) (j : ℕ) :
    B * (∏ i ∈ s, (1 + p i * x i)) =
      (B - x j) * (∏ i ∈ s, (1 + p i * Function.update x j 0 i)) +
      x j * (∏ i ∈ s, (1 + p i * Function.update x j B i)) := by
  have h (a : ℝ) : ∏ i ∈ s.erase j, (1 + p i * Function.update x j a i) =
      ∏ i ∈ s.erase j, (1 + p i * x i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  by_cases hj : j ∈ s
  · rw [← mul_prod_erase s _ hj, ← mul_prod_erase s (fun i => 1 + p i *
      Function.update x j 0 i) hj, ← mul_prod_erase s (fun i => 1 + p i *
      Function.update x j B i) hj, h, h, Function.update_self, Function.update_self]
    ring
  · simp only [erase_eq_of_notMem hj] at h
    rw [h, h]
    ring

theorem from_endpoints {F : Finset (Finset ℕ)} {D : Finset ℕ} {p x : ℕ → ℝ} {K B : ℝ}
    (hb : 0 < B) (j : ℕ) (hx : x j ∈ Set.Icc 0 B)
    (lo : polynomial F (Function.update x j 0) ≤ upper D p (Function.update x j 0) K)
    (hi : polynomial F (Function.update x j B) ≤ upper D p (Function.update x j B) K) :
    polynomial F x ≤ upper D p x K := by
  have hn := add_le_add (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hx.2))
    (mul_le_mul_of_nonneg_left hi hx.1)
  apply le_of_mul_le_mul_left _ hb
  unfold polynomial upper at *
  have h (s : Finset ℕ) := chord s (fun _ => 1) x B j
  simp only [one_mul] at h
  have hsum := Finset.sum_congr (s₁ := F) (s₂ := F) rfl (fun s _ => h s)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hsum, mul_left_comm, chord D p x B j]
  convert hn using 1
  ring

theorem vertices {F : Finset (Finset ℕ)} {D : Finset ℕ} {p : ℕ → ℝ} {K B : ℝ}
    (hf : ∀ s ∈ F, s ⊆ D) (hb : 0 < B)
    (hv : ∀ S ⊆ D, polynomial F (vertex B S) ≤ upper D p (vertex B S) K)
    (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ D, x i ∈ Set.Icc 0 B)
    (ht : ∀ i ∈ D, i ∉ T → x i = 0 ∨ x i = B) :
    polynomial F x ≤ upper D p x K := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    let S := D.filter fun i => x i = B
    have hs (i : ℕ) (hi : i ∈ D) : x i = vertex B S i := by
      rcases ht i hi (notMem_empty i) with h|h
      · simp [vertex, S, hi, h, hb.ne]
      · simp [vertex, S, hi, h]
    have he : polynomial F x = polynomial F (vertex B S) :=
      sum_congr rfl fun s h => prod_congr rfl fun i hi => by rw [hs i (hf s h hi)]
    have hp : upper D p x K = upper D p (vertex B S) K :=
      congrArg (K * ·) (prod_congr rfl fun i hi => by rw [hs i hi])
    rw [he,hp]
    exact hv S (filter_subset _ _)
  | @insert j T _ ih =>
    by_cases hj : j ∈ D
    · have endpoint (a : ℝ) (ha : a = 0 ∨ a = B) :
          polynomial F (Function.update x j a) ≤ upper D p (Function.update x j a) K := by
        apply ih
        · intro i hi
          by_cases h : i = j
          · subst i
            rcases ha with rfl|rfl <;> simpa using hb.le
          · rw [Function.update_of_ne h]
            exact hx i hi
        · intro i hi hn
          by_cases h : i = j
          · simpa only [h, Function.update_self] using ha
          · rw [Function.update_of_ne h]
            exact ht i hi (by simp [h, hn])
      exact from_endpoints hb j (hx j hj) (endpoint 0 (.inl rfl)) (endpoint B (.inr rfl))
    · exact ih x hx fun i hi hn => ht i hi (by
        have he : i ≠ j := fun eq => hj (eq ▸ hi)
        simp [he,hn])

def mark (p : ℕ → ℝ) (S : Finset ℕ) (B : ℝ) (s : Finset ℕ) : ℝ :=
  ∏ i ∈ s, (1 + p i * vertex B S i)

theorem add_mark (p : ℕ → ℝ) {S : Finset ℕ} {j : ℕ} (hj : j ∉ S) (B : ℝ)
    (s : Finset ℕ) :
    mark p (insert j S) B s =
      mark p S B s + p j * B * (if j ∈ s then mark p S B s else 0) := by
  have h (x : Finset ℕ) (hx : j ∉ x) : mark p (insert j S) B x = mark p S B x := by
    apply prod_congr rfl
    intro i hi
    have he : i ≠ j := fun he => hx (he ▸ hi)
    simp [vertex, he]
  by_cases hit : j ∈ s
  · have hm := h (s.erase j) (notMem_erase _ _)
    unfold mark at *
    rw [ite_eq_left hit, ← mul_prod_erase s (fun i => 1 + p i * vertex B (insert j S) i) hit,
      ← mul_prod_erase s (fun i => 1 + p i * vertex B S i) hit, hm]
    simp only [vertex, mem_insert_self, ite_true, ite_eq_right hj]
    ring
  · rw [h s hit, ite_eq_right hit, mul_zero, add_zero]

def bonus (F : Finset (Finset ℕ)) (S : Finset ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ F with j ∈ s, mark (fun _ => 1) S B s

theorem add_vertex (F : Finset (Finset ℕ)) {S : Finset ℕ} {j : ℕ} (hj : j ∉ S) (B : ℝ) :
    polynomial F (vertex B (insert j S)) =
      polynomial F (vertex B S) + B * bonus F S B j := by
  have h := Finset.sum_congr (s₁ := F) (s₂ := F) rfl fun s _ =>
    add_mark (fun _ => 1) hj B s
  unfold mark at h
  simpa only [bonus, polynomial, mark, one_mul, sum_filter, sum_add_distrib, mul_sum] using h

def lower (i j : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if i ∈ s then s else insert i (s.erase j)

theorem lower_mem {F : Finset (Finset ℕ)} (hf : Avoidance.initial F)
    {i j : ℕ} (h : i < j) {s : Finset ℕ} (hs : s ∈ F) (hj : j ∈ s) :
    lower i j s ∈ F ∧ i ∈ lower i j s := by
  unfold lower
  by_cases hi : i ∈ s
  · simp [hi, hs]
  rw [ite_eq_right hi]
  refine ⟨hf s hs _ ?_ ?_, mem_insert_self _ _⟩
  · rw [card_insert_of_notMem (fun hh => hi (mem_erase.mp hh).2), card_erase_of_mem hj]
    have := card_pos.mpr ⟨j,hj⟩
    omega
  · apply Finset.Colex.toColex_le_toColex.mpr
    intro a ha hna
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨j,hj,by simp [h.ne'], h.le⟩
    · exact (hna (mem_erase.mp ha).2).elim

theorem restore {i j : ℕ} (h : i < j) {s : Finset ℕ} (hj : j ∈ s) :
    lower j i (lower i j s) = s := by
  by_cases hi : i ∈ s
  · simp [lower, hi, hj]
  have hne : i ∉ s.erase j := fun he => hi (mem_erase.mp he).2
  simp [lower, hi, h.ne', erase_insert hne, insert_erase hj]

theorem earlier_bonus {F : Finset (Finset ℕ)} (hf : Avoidance.initial F)
    {B : ℝ} (hb : 0 ≤ B) {S : Finset ℕ} {i j : ℕ}
    (hi : i ∉ S) (hj : j ∉ S) (h : i < j) :
    bonus F S B j ≤ bonus F S B i := by
  unfold bonus
  apply sum_le_sum_of_injOn (lower i j)
  · intro a ha b hb' he
    exact (restore h (mem_filter.mp ha).2).symm.trans
      ((congrArg (lower j i) he).trans (restore h (mem_filter.mp hb').2))
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hj'⟩ := mem_filter.mp hs
    exact mem_filter.mpr (lower_mem hf h hs hj')
  · intro s hs
    have hj' := (mem_filter.mp hs).2
    by_cases hi' : i ∈ s
    · simp [lower,hi']
    · have hn : i ∉ s.erase j := fun hh => hi' (mem_erase.mp hh).2
      unfold mark
      rw [lower, ite_eq_right hi', prod_insert hn, ← mul_prod_erase s _ hj']
      simp [vertex, hi, hj]
  · intro s _ _
    apply prod_nonneg
    intro x _
    simp only [vertex, one_mul]
    split <;> linarith

def compressed (p : ℕ → ℝ) (D S : Finset ℕ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ S, i < j → p i = p j → i ∈ S

theorem compress {F : Finset (Finset ℕ)} {D : Finset ℕ} {p : ℕ → ℝ} {K B : ℝ}
    (hf : Avoidance.initial F) (hb : 0 < B)
    (hv : ∀ S ⊆ D, compressed p D S → polynomial F (vertex B S) ≤ upper D p (vertex B S) K)
    (S : Finset ℕ) (hs : S ⊆ D) :
    polynomial F (vertex B S) ≤ upper D p (vertex B S) K := by
  by_cases hc : compressed p D S
  · exact hv S hs hc
  unfold compressed at hc
  push Not at hc
  obtain ⟨i,hi,j,hj,hij,hp,hn⟩ := hc
  let T := S.erase j
  have hi' : i ∉ T := fun h => hn (mem_erase.mp h).2
  have hj' : j ∉ T := notMem_erase _ _
  have hs' : insert i T ⊆ D := insert_subset hi (Subset.trans (erase_subset _ _) hs)
  have step := compress hf hb hv _ hs'
  have he : insert j T = S := insert_erase hj
  have hu : upper D p (vertex B (insert i T)) K = upper D p (vertex B (insert j T)) K := by
    change K * mark p _ B _ = K * mark p _ B _
    rw [add_mark p hi', add_mark p hj', hp, ite_eq_left hi, ite_eq_left (hs hj)]
  have hm := mul_le_mul_of_nonneg_left (earlier_bonus hf hb.le hi' hj' hij) hb.le
  rw [hu, add_vertex F hi'] at step
  rw [← he, add_vertex F hj']
  exact (add_le_add_right hm _).trans step
termination_by ∑ i ∈ S, i
decreasing_by
  rw [sum_insert hi', ← add_sum_erase S _ hj]
  exact Nat.add_lt_add_right hij _

theorem bound {F : Finset (Finset ℕ)} {D : Finset ℕ} {p x : ℕ → ℝ} {K B : ℝ}
    (hf : ∀ s ∈ F, s ⊆ D) (hin : Avoidance.initial F) (hb : 0 < B)
    (hc : ∀ S ⊆ D, compressed p D S → polynomial F (vertex B S) ≤ upper D p (vertex B S) K)
    (hx : ∀ i ∈ D, x i ∈ Set.Icc 0 B) : polynomial F x ≤ upper D p x K :=
  vertices hf hb (compress hin hb hc) D x hx fun _ hi h => False.elim (h hi)

theorem pair_saving {A C a b β ε : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b)
    (he : 0 ≤ ε) (hc : 95 * C ≤ 30 * A) (h : ε * (95 + 30 * b) ≤ 95 * (a + b - β)) :
    β * A + a * b * C ≤ (a - ε + b) * A + (a - ε) * b * C := by
  linarith only [mul_le_mul_of_nonneg_right h ha,
    mul_le_mul_of_nonneg_left hc (mul_nonneg he hb)]

end AkitaOriginal.PrefixRatio
