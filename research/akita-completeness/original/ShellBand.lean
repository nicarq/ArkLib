import ShellProfile

open Finset AkitaFilter
open scoped Classical

namespace AkitaOriginal.Stock.Incidence
attribute [local irreducible] shell
noncomputable section

private def index : Fin 32 × Fin 4 ≃ Fin 128 := finProdFinEquiv

private def block (c : Word 128) (a : Fin 4) : Block := fun j => c (index (j,a))
private def weight (c : Word 128) (a : Fin 4) := (supp (block c a)).card
private def rot (a : Fin 4) := oddRoot 128 0 ^ a.val

private theorem rot_norm (a : Fin 4) : ‖rot a‖ = 1 := by
  rw [rot, norm_pow, norm_eq_one_of_pow_eq_neg_one (oddRoot_pow _), one_pow]

private theorem reduce_root : oddRoot 128 0 ^ 4 = oddRoot 32 0 := by
  unfold oddRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem fiber (c : Word 128) (hc : IsShell 31 c) (a : Fin 4) :
    IsShell (weight c a) (block c a) := ⟨fun j => hc.1 (index (j,a)), rfl⟩

private theorem weights (c : Word 128) (hc : IsShell 31 c) :
    weight c 0 + weight c 1 + weight c 2 + weight c 3 = 31 := by
  have he := hc.energy
  rw [← index.sum_comp (fun i => c i ^ 2), Fintype.sum_prod_type_right, Fin.sum_univ_four] at he
  have hs (a : Fin 4) : ∑ j, c (index (j,a)) ^ 2 = (weight c a : ℤ) := (fiber c hc a).energy
  simp_rw [hs] at he
  exact_mod_cast he

private theorem value_eq (c : Word 128) : eval c (oddRoot 128 0) =
    rot 0 * value (block c 0) + rot 1 * value (block c 1) +
    rot 2 * value (block c 2) + rot 3 * value (block c 3) := by
  have he (a : Fin 4) :
      ∑ j : Fin 32, (c (index (j,a)) : ℂ) * oddRoot 128 0 ^ (index (j,a)).val =
        rot a * value (block c a) := by
    rw [value, eval, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hi : (index (j,a)).val = a.val + 4 * j.val := by rfl
    rw [hi, pow_add, pow_mul, reduce_root]
    unfold rot block
    ring
  unfold eval
  rw [← index.sum_comp (fun i => (c i : ℂ) * oddRoot 128 0 ^ i.val),
    Fintype.sum_prod_type_right, Fin.sum_univ_four, he, he, he, he]

private def blocks (c : Word 128) :=
  (block c 0, block c 1, block c 2, block c 3)

private theorem blocks_inj : Function.Injective blocks := by
  intro c c' h
  have hh : ∀ a : Fin 4, block c a = block c' a := by
    simp only [blocks, Prod.mk.injEq] at h
    intro a
    fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  funext i
  obtain ⟨⟨j,a⟩,rfl⟩ := index.surjective i
  exact congrFun (hh a) j

private theorem in_band {c : Word 128} (hc : c ∈ band 128 0) :
    IsShell 31 c ∧ InRing (eval c (oddRoot 128 0)) := by
  rw [band, mem_filter, mem_shell] at hc
  exact hc

private theorem inject_bound {ι κ : Type} [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (g : κ → ℝ) (f : ι → κ) (h : Function.Injective f)
    (hf : ∀ i ∈ S, f i ∈ T) (hg : ∀ i ∈ S, 1 ≤ g (f i)) (hn : ∀ x, 0 ≤ g x) :
    ∑ _i ∈ S, (1 : ℝ) ≤ ∑ j ∈ T, g j := by
  refine sum_le_sum_of_injOn f h.injOn ?_ hg (fun j _ _ => hn j)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact hf i hi

private theorem fiber_le {a b c d : ℕ} (S : Finset (Word 128))
    (hs : ∀ f ∈ S, f ∈ band 128 0 ∧ weight f 0 = a ∧ weight f 1 = b ∧
      weight f 2 = c ∧ weight f 3 = d) :
    ∑ _f ∈ S, (1 : ℝ) ≤ mass a b c d (rot 0) (rot 1) (rot 2) (rot 3) := by
  let g := fun p : Block × Block × Block × Block =>
    mark (rot 0 * value p.1 + rot 1 * value p.2.1 + rot 2 * value p.2.2.1 + rot 3 * value p.2.2.2)
  let T := shell 32 a ×ˢ shell 32 b ×ˢ shell 32 c ×ˢ shell 32 d
  have hm : mass a b c d (rot 0) (rot 1) (rot 2) (rot 3) = ∑ p ∈ T, g p := by
    simp only [T, g, sum_product, mass]
  rw [hm]
  refine inject_bound S T g blocks blocks_inj ?_ ?_ ?_
  · intro f hf
    have hf' := hs f hf
    have hm (i : Fin 4) (w : ℕ) (hw : weight f i = w) : block f i ∈ shell 32 w := by
      rw [mem_shell, ← hw]
      exact fiber f (in_band hf'.1).1 i
    simp only [blocks, T, mem_product]
    exact ⟨hm 0 a hf'.2.1, hm 1 b hf'.2.2.1, hm 2 c hf'.2.2.2.1, hm 3 d hf'.2.2.2.2⟩
  · intro f hf
    have hh := (in_band (hs f hf).1).2
    rw [value_eq] at hh
    simp only [g, blocks, mark, hh, ↓reduceIte, le_refl]
  · intro p
    unfold g mark
    split <;> norm_num

private theorem partition {ι : Type} (S : Finset ι) (f : ι → Fin 4 → ℕ)
    (hs : ∀ i ∈ S, f i 0 + f i 1 + f i 2 + f i 3 = 31)
    (P : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hp : ∀ a b c d, a+b+c+d = 31 → ∀ T : Finset ι,
      (∀ i ∈ T, i ∈ S ∧ f i 0 = a ∧ f i 1 = b ∧ f i 2 = c ∧ f i 3 = d) →
      ∑ _i ∈ T, (1 : ℝ) ≤ P a b c d) :
    (S.card : ℝ) ≤ ∑ a ∈ range 32, ∑ b ∈ range (32-a), ∑ c ∈ range (32-a-b),
      P a b c (31-a-b-c) := by
  have h0 (i) (hi : i ∈ S) : f i 0 ∈ range 32 :=
    mem_range.mpr (by have := hs _ hi; omega)
  have he : (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
  rw [he, ← sum_fiberwise_of_maps_to h0]
  refine sum_le_sum fun a ha => ?_
  have h1 (i) (hi : i ∈ S.filter fun i => f i 0 = a) : f i 1 ∈ range (32-a) := by
    obtain ⟨h,he⟩ := mem_filter.mp hi
    exact mem_range.mpr (by have := hs _ h; omega)
  rw [← sum_fiberwise_of_maps_to h1]
  refine sum_le_sum fun b hb => ?_
  have h2 (i) (hi : i ∈ (S.filter fun i => f i 0 = a).filter fun i => f i 1 = b) :
      f i 2 ∈ range (32-a-b) := by
    simp only [mem_filter] at hi
    exact mem_range.mpr (by have := hs _ hi.1.1; omega)
  rw [← sum_fiberwise_of_maps_to h2]
  refine sum_le_sum fun c hc => hp _ _ _ _ ?_ _ ?_
  · simp only [mem_range] at ha hb hc
    omega
  · intro i hi
    simp only [mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2, hi.2, by have := hs i hi.1.1.1; omega⟩

private def term (a b c d : ℕ) :=
  select a b c d * (Nat.choose 32 a * Nat.choose 32 b * Nat.choose 32 c * Nat.choose 32 d)

private theorem term_eq {a b c d : ℕ} (h : a+b+c+d = 31) :
    size a b c d * ((select a b c d : ℝ) / 10^9) = (term a b c d : ℝ) * 2^31 / 10^9 := by
  unfold size term
  simp only [card_shell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← h, pow_add, pow_add, pow_add]
  ring

theorem band_bound (hf : FourPositions (shell 32 4) value) :
    (#(band 128 0) : ℝ) ≤ (priceSum : ℝ) * 2^31 / 10^9 := by
  have hh := partition (band 128 0) weight (fun f h => weights _ (in_band h).1)
    (fun a b c d => (term a b c d : ℝ) * 2^31 / 10^9)
    (fun a b c d h S hs => (fiber_le S hs).trans ((profile_bound hf h (rot_norm 0)
      (rot_norm 1) (rot_norm 2) (rot_norm 3)).trans (term_eq h).le))
  unfold priceSum
  simp only [sumTo_eq, Nat.cast_sum, sum_mul, sum_div]
  exact hh

theorem annulus_of_four (hf : FourPositions (shell 32 4) value) : AnnulusOne 128 := by
  have hh := band_bound hf
  have hu : (priceSum : ℝ) ≤ 5800 * (Nat.choose 128 31 : ℝ) := by exact_mod_cast total_price
  have h : 10^9 * (#(band 128 0) : ℝ) ≤ 6825 * ((Nat.choose 128 31 : ℝ) * 2^31) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose 128 31)]
  unfold AnnulusOne
  rw [card_shell]
  exact_mod_cast h

end
end AkitaOriginal.Stock.Incidence
