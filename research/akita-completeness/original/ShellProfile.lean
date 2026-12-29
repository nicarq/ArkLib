import ShellSchedule

open Finset AkitaFilter

namespace AkitaOriginal.Stock.Incidence
attribute [local irreducible] shell
noncomputable section

def mass (a b c d : ℕ) (A B C D : ℂ) :=
  ∑ i ∈ shell 32 a, ∑ j ∈ shell 32 b, ∑ k ∈ shell 32 c, ∑ l ∈ shell 32 d,
    mark (A * value i + B * value j + C * value k + D * value l)

def size (a b c d : ℕ) : ℝ :=
  (#(shell 32 a) : ℝ) * #(shell 32 b) * #(shell 32 c) * #(shell 32 d)

private def Valid (a b c d p : ℕ) : Prop :=
  ∀ A B C D : ℂ, ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → ‖D‖ = 1 →
    mass a b c d A B C D ≤ size a b c d * (p / (10:ℝ)^9)

private theorem swap12 {a b c d p : ℕ} (h : Valid b a c d p) : Valid a b c d p := by
  intro A B C D hA hB hC hD
  have he : mass a b c d A B C D = mass b a c d B A C D := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [add_comm (A * value i)]
  rw [he, show size a b c d = size b a c d by unfold size; ring]
  exact h B A C D hB hA hC hD

private theorem swap23 {a b c d p : ℕ} (h : Valid a c b d p) : Valid a b c d p := by
  intro A B C D hA hB hC hD
  have he : mass a b c d A B C D = mass a c b d A C B D := by
    unfold mass
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [add_right_comm (A * value i)]
  rw [he, show size a b c d = size a c b d by unfold size; ring]
  exact h A C B D hA hC hB hD

private theorem swap34 {a b c d p : ℕ} (h : Valid a b d c p) : Valid a b c d p := by
  intro A B C D hA hB hC hD
  have he : mass a b c d A B C D = mass a b d c A B D C := by
    unfold mass
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [add_right_comm _ (C * value k)]
  rw [he, show size a b c d = size a b d c by unfold size; ring]
  exact h A B D C hA hB hD hC

private theorem mass_le_size (a b c d : ℕ) (A B C D : ℂ) :
    mass a b c d A B C D ≤ size a b c d := by
  have he (z : ℂ) : mark z ≤ 1 := by unfold mark; split <;> norm_num
  unfold mass size
  refine (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => he _).trans (le_of_eq ?_)
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem selected {a b c d : ℕ} (hf : FourPositions (shell 32 4) value)
    (hs : a+b+c+d = 31) (hb : a < 21 → 4 ≤ b) : Valid a b c d (tariff a b) := by
  intro A B C D hA hB hC hD
  by_cases ha : a ≥ 21
  · norm_num [tariff, ha]
    exact mass_le_size a b c d A B C D
  have hlt : a < 21 := by omega
  specialize hb hlt
  have hb' : b ≤ 31 := by omega
  have hm := moment_add (moment_add moment_empty c (by omega) C hC) d (by omega) D hD
  have hp := price_valid hlt hb'
  have hh := two_blocks hf hm (b-4) (a-ySize a) (ySize a)
    (by unfold ySize; omega) hB hA hp
  rw [Nat.sub_add_cancel (by unfold ySize; omega : ySize a ≤ a), Nat.sub_add_cancel hb] at hh
  simp only [sum_product, sum_singleton, add_zero, card_product, card_singleton, one_mul,
    Nat.cast_mul] at hh
  have he : mass a b c d A B C D =
      ∑ k ∈ shell 32 c, ∑ l ∈ shell 32 d, ∑ i ∈ shell 32 a, ∑ j ∈ shell 32 b,
        mark (A * value i + (B * value j + (D * value l + C * value k))) := by
    unfold mass
    simp_rw [sum_comm (s := shell 32 b) (t := shell 32 c)]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [sum_comm (s := shell 32 b) (t := shell 32 d)]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [he]
  refine hh.trans ?_
  rw [show size a b c d =
    ((#(shell 32 c) : ℝ) * #(shell 32 d)) * #(shell 32 a) * #(shell 32 b) by unfold size; ring]
  exact mul_le_mul_of_nonneg_left (tariff_valid hlt hb') (by positivity)

private theorem second {a b c d : ℕ} (hf : FourPositions (shell 32 4) value)
    (hs : a+b+c+d = 31) : Valid a b c d (chooseB a b c d) := by
  unfold chooseB
  split
  next h =>
    apply selected hf hs
    unfold priority at h
    split_ifs at h <;> omega
  next h =>
    split
    next h' =>
      apply swap23
      apply selected hf (by omega)
      unfold priority at h h'
      split_ifs at h h' <;> omega
    next h' =>
      apply swap23
      apply swap34
      apply swap23
      apply selected hf (by omega)
      unfold priority at h h'
      split_ifs at h h' <;> omega

theorem profile_bound {a b c d : ℕ} (hf : FourPositions (shell 32 4) value)
    (hs : a+b+c+d = 31) {A B C D : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hC : ‖C‖ = 1) (hD : ‖D‖ = 1) :
    mass a b c d A B C D ≤ size a b c d * ((select a b c d : ℝ) / 10^9) := by
  have hh : Valid a b c d (select a b c d) := by
    unfold select
    split
    · exact second hf hs
    split
    · exact swap12 (second hf (by omega))
    split
    · exact swap12 (swap23 (swap12 (second hf (by omega))))
    · exact swap12 (swap23 (swap34 (swap23 (swap12 (second hf (by omega))))))
  exact hh A B C D hA hB hC hD

end
end AkitaOriginal.Stock.Incidence
