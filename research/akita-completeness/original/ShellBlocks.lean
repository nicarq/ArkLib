import ShellSplit

open Finset AkitaFilter
open scoped Classical

namespace AkitaOriginal.Stock.Incidence
attribute [local irreducible] shell
noncomputable section

abbrev Block := Word 32

def count (h t : ℕ) := (32-h).choose t * 2^t

def mark (z : ℂ) : ℝ := if InRing z then 1 else 0

private theorem value_add (a b : Block) : value (a+b) = value a + value b := by
  simp [value, eval, add_mul, sum_add_distrib]

theorem four_rotated (hf : FourPositions (shell 32 4) value) (r : ℂ) (hr : ‖r‖ = 1) :
    FourPositions (shell 32 4) (fun i => r * value i) := by
  refine ⟨hf.size, ?_, ?_, ?_, ?_⟩
  · simpa only [norm_mul, hr, one_mul] using hf.norm
  · simp only [← mul_sub, norm_mul, hr, one_mul]
    exact hf.separation
  · simp only [norm_mul, hr, one_mul]
    exact hf.radial
  · simp only [pairWeight, ← mul_sub, norm_mul, hr, one_mul]
    exact hf.inverse

private theorem with_split {ι : Type} (S : Finset ι) (h t : ℕ) (g : ι → Block → ℝ) :
    (∑ p ∈ S ×ˢ shell 32 h, ∑ b ∈ fresh p.2 t, g p.1 (p.2+b)) =
      ((h+t).choose t : ℝ) * ∑ p ∈ S ×ˢ shell 32 (h+t), g p.1 p.2 := by
  rw [sum_product, sum_product, mul_sum]
  exact sum_congr rfl fun i _ => sum_split h t (g i)

private theorem with_size {ι : Type} (S : Finset ι) (h t : ℕ) :
    ((h+t).choose t : ℝ) * (#(S ×ˢ shell 32 (h+t)) : ℝ) =
      (#(S ×ˢ shell 32 h) : ℝ) * count h t := by
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul, mul_left_comm, split_count]
  unfold count
  ring

private theorem with_marginal {ι : Type} (S : Finset ι) (h r : ℕ) (f : Block → ℝ) :
    (∑ p ∈ (S ×ˢ shell 32 h) ×ˢ shell 32 r, ∑ x ∈ fresh p.1.2 4, f x) *
      (#(shell 32 4) : ℝ) =
      (#((S ×ˢ shell 32 h) ×ˢ shell 32 r) : ℝ) * (count h 4 : ℝ) *
        ∑ x ∈ shell 32 4, f x := by
  simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum, card_product, Nat.cast_mul]
  have hm := marginal h 4 f
  unfold count
  linear_combination (S.card : ℝ) * #(shell 32 r) * hm

private theorem with_moment {ι : Type} {S : Finset ι} {Z : ι → ℂ} {n : ℕ}
    (hz : MomentBound S Z n) (h r y : ℕ) (hn : r+y+(h+n) = 27)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℕ) (hk : k ≤ 3) :
    ∑ p ∈ (S ×ˢ shell 32 h) ×ˢ shell 32 r, ∑ b ∈ fresh p.2 y,
      (‖v * value (p.2+b) + (u * value p.1.2 + Z p.1.1)‖ ^ 2) ^ k ≤
      (#((S ×ˢ shell 32 h) ×ˢ shell 32 r) : ℝ) * count r y * (k.factorial * (27 : ℝ)^k) := by
  have hm := moment_add (moment_add hz h (by omega) _ hu) (r+y) (by omega) _ hv k hk
  rw [hn] at hm
  rw [with_split (S ×ˢ shell 32 h) r y (fun p b =>
    (‖v * value b + (u * value p.2 + Z p.1)‖ ^ 2) ^ k)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, with_size, Nat.cast_ofNat]

private theorem edge_total {ι : Type} (S : Finset ι) (Z : ι → ℂ) (h r y : ℕ) (u v : ℂ) :
    (∑ p ∈ (S ×ˢ shell 32 h) ×ˢ shell 32 r, ∑ b ∈ fresh p.2 y, ∑ x ∈ fresh p.1.2 4,
      edge (u * value x) (v * value (p.2+b) + (u * value p.1.2 + Z p.1.1))) =
    ((r+y).choose y : ℝ) * (h+4).choose 4 *
      (∑ p ∈ S, ∑ a ∈ shell 32 (r+y), ∑ b ∈ shell 32 (h+4),
        mark (v * value a + (u * value b + Z p))) := by
  rw [with_split (S ×ˢ shell 32 h) r y (fun p a => ∑ x ∈ fresh p.2 4,
    edge (u * value x) (v * value a + (u * value p.2 + Z p.1)))]
  rw [mul_assoc]
  congr 1
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_split h 4 (fun b => mark (v * value a + (u * value b + Z p)))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
  change mark _ = mark _
  congr 1
  rw [value_add]
  ring

theorem two_blocks {ι : Type} {S : Finset ι} {Z : ι → ℂ} {n : ℕ}
    (hf : FourPositions (shell 32 4) value) (hz : MomentBound S Z n)
    (h r y : ℕ) (hn : r+y+(h+n) = 27) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {q : ℝ} (hp : Price (count h 4) (count r y) y q) :
    (∑ p ∈ S, ∑ a ∈ shell 32 (r+y), ∑ b ∈ shell 32 (h+4),
        mark (v * value a + (u * value b + Z p))) ≤
      S.card * (#(shell 32 (r+y)) : ℝ) * #(shell 32 (h+4)) *
        (2 * 27^2 / ((count h 4 : ℝ) * 8.99^4) + q) := by
  let E := (S ×ˢ shell 32 h) ×ˢ shell 32 r
  let X := fun p : (ι × Block) × Block => fresh p.1.2 4
  let Y := fun p : (ι × Block) × Block => fresh p.2 y
  let W := fun (p : (ι × Block) × Block) (a : Block) =>
    v * value (p.2+a) + (u * value p.1.2 + Z p.1.1)
  have hl : 0 < count h 4 := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hx (b) (hb : b ∈ E) : (X b).card = count h 4 :=
    fresh_card (mem_shell.mp (mem_product.mp (mem_product.mp hb).1).2) _
  have hi (p) (a b : Block) : ‖eval a (oddRoot 32 0) - eval b (oddRoot 32 0)‖ =
      ‖W p a - W p b‖ := by
    unfold W
    rw [add_sub_add_right_eq_sub, ← mul_sub, value_add, value_add, add_sub_add_left_eq_sub,
      norm_mul, hv, one_mul]
    rfl
  have h4 := with_moment hz h r y hn hu hv 2 (by decide)
  have h6 := with_moment hz h r y hn hu hv 3 (by decide)
  rw [show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] at h4
  rw [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at h6
  have hh := average (X := X) (W := W) (Y := Y) (four_rotated hf u hu) hp hl
    (fun _ _ => filter_subset _ _) hx (with_marginal S h r)
    (fun _ _ _ ha => (mem_fresh.mp ha).1) (fun p _ a _ b _ => hi p a b) h4 h6
  unfold W X Y E at hh
  rw [edge_total] at hh
  have hr : (0 : ℝ) < (r+y).choose y := by exact_mod_cast Nat.choose_pos (by omega)
  have ht : (0 : ℝ) < (h+4).choose 4 := by exact_mod_cast Nat.choose_pos (by omega)
  apply le_of_mul_le_mul_left _ (mul_pos hr ht)
  refine hh.trans (le_of_eq ?_)
  have h1 := split_count (d := 32) r y
  have h2 := split_count (d := 32) h 4
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  unfold count
  conv_rhs =>
    rw [← mul_assoc, show ((r+y).choose y : ℝ) * (h+4).choose 4 *
      ((S.card : ℝ) * #(shell 32 (r+y)) * #(shell 32 (h+4))) =
      (S.card : ℝ) * ((r+y).choose y * (#(shell 32 (r+y)) : ℝ)) *
      ((h+4).choose 4 * (#(shell 32 (h+4)) : ℝ)) by ring, h1, h2]
  ring

end
end AkitaOriginal.Stock.Incidence
