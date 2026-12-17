import Frequency
import RowSpace

open Module Finset

namespace SuffixRank

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem removeAdaptive (L Z A : Submodule K V) (p : V →ₗ[K] W) (C : Submodule K W)
    (inside : A ≤ Z) (seen : A.map p ≤ C) :
    ((L ⊔ A) ⊓ Z).map p ≤ (L ⊓ Z).map p ⊔ C := by
  rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have h : u ∈ Z := by simpa only [add_sub_cancel_right] using Z.sub_mem hz (inside hv)
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨p u, ⟨u, ⟨hu, h⟩, rfl⟩, p v, seen ⟨v, hv, rfl⟩, rfl⟩

omit [FiniteDimensional K W] in
theorem supportedWhole (M T Z : Submodule K V) (p : V →ₗ[K] W) (r t : ℕ)
    (sub : M ≤ T) (initial : finrank K (M ⊓ Z : Submodule K V) ≤ 1024*r)
    (extra : finrank K T ≤ finrank K M + 1024*t) :
    finrank K ((T ⊓ Z).map p) ≤ 1024*(r+t) := by
  have a := Retained.rowIncrement M T Z p (1024*t) sub extra
  have b := Retained.projectRank (M ⊓ Z) p
  omega

theorem pairCharge (B D P : Submodule K W) (s : W ≃ₗ[K] W) (m c : ℕ)
    (sub : B ≤ D) (base : finrank K B ≤ 1024*m)
    (extra : finrank K D ≤ finrank K B + c)
    (stable : B.map s.toLinearMap ≤ B)
    (apart : (B ⊓ P) ⊓ (B ⊓ P).map s.toLinearMap = ⊥) :
    finrank K D ≤ 1024*m+c ∧ finrank K (D ⊓ P : Submodule K W) ≤ 512*m+c := by
  have moved : (B ⊓ P).map s.toLinearMap ≤ B :=
    (Submodule.map_mono (show B ⊓ P ≤ B from inf_le_left)).trans stable
  have h := ImageFrequency.halfDimension B (B ⊓ P) s inf_le_left moved apart
  have a := B.finrank_sup_add_finrank_inf_eq P
  have b := D.finrank_sup_add_finrank_inf_eq P
  have d := Submodule.finrank_mono (sup_le_sup_right sub P)
  omega

theorem listDimensions (T L Z : Submodule K V) (p : V →ₗ[K] W) (A P : Submodule K W)
    (s : W ≃ₗ[K] W) (m c a : ℕ) (sub : T ≤ L)
    (base : finrank K ((T ⊓ Z).map p) ≤ 1024*m)
    (extra : finrank K L ≤ finrank K T+c) (adapt : finrank K A ≤ a)
    (stable : ((T ⊓ Z).map p).map s.toLinearMap ≤ (T ⊓ Z).map p)
    (apart : ((T ⊓ Z).map p ⊓ P) ⊓ ((T ⊓ Z).map p ⊓ P).map s.toLinearMap = ⊥) :
    finrank K ((L ⊓ Z).map p ⊔ A : Submodule K W) ≤ 1024*m+(c+a) ∧
    finrank K (((L ⊓ Z).map p ⊔ A) ⊓ P : Submodule K W) ≤ 512*m+(c+a) := by
  apply pairCharge ((T ⊓ Z).map p) _ _ s _ _ _ base _ stable apart
  · exact le_sup_of_le_left (Submodule.map_mono (inf_le_inf sub le_rfl))
  · have inc := Retained.rowIncrement T L Z p c sub extra
    have add := ((L ⊓ Z).map p).finrank_sup_add_finrank_inf_eq A
    omega

theorem countAdaptive {ι α β : Type*} [Fintype ι] [DecidableEq β]
    (s : Finset α) (ix : Finset ι) (bad : ι → Finset α) (g : α → β)
    (k n : ℕ) (cover : ∀ a ∈ s, ∃ i ∈ ix, a ∈ bad i)
    (size : ∀ i ∈ ix, ((bad i).image g).card ≤ n)
    (atoms : ∀ b, #{a ∈ s | g a = b} ≤ k) : s.card ≤ ix.card*n*k := by
  classical
  have incl : s.image g ⊆ ix.biUnion (fun i => (bad i).image g) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨i, hi, h⟩ := cover a ha
    exact mem_biUnion.mpr ⟨i, hi, mem_image_of_mem g h⟩
  have card : (s.image g).card ≤ ix.card*n := by
    refine ((card_le_card incl).trans card_biUnion_le).trans ?_
    simpa using (sum_le_sum size)
  calc
    s.card = ∑ b ∈ s.image g, #{a ∈ s | g a = b} :=
      card_eq_sum_card_fiberwise (fun _ ha => mem_image_of_mem g ha)
    _ ≤ ∑ _b ∈ s.image g, k := sum_le_sum fun b _ => atoms b
    _ ≤ ix.card*n*k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right k card

def slices (whole total : ℕ) : ℕ := whole + (total-whole+1)/2

theorem endpoints (w u v d : ℕ) (plus : w+u ≤ d) (minus : w+v ≤ d) :
    slices w (w+u+v) ≤ d := by unfold slices; omega

def eligible (r R h f t cost : ℕ) : Prop :=
  R+t+cost ≤ 8*slices f t ∧
  (r+t+cost ≤ 8*slices h t ∨ r+t+cost+2 ≤ 8*slices f t)

theorem middle (h f t : ℕ) (act : 2 ≤ h) (sub : h ≤ f) (all : f ≤ t) :
    eligible 0 0 h f t 14 := by unfold eligible slices; omega

theorem early (r R h f t : ℕ) (small : r ≤ R) (bound : R ≤ 2)
    (act : 2 ≤ f) (sub : f ≤ t) :
    eligible r R h f t 10 := by unfold eligible slices; omega

theorem extraRow (r R h f t : ℕ) (small : r ≤ R) (bound : R ≤ 2)
    (act : 2 ≤ f) (sub : f ≤ t) (more : 3 ≤ t) :
    eligible r R h f t 14 := by unfold eligible slices; omega

theorem outsideSupport {ι : Type*} (m v : ι → K) (i j : ι)
    (mi : m i ≠ 0) (vi : v i = 0) (vj : v j ≠ 0) :
    ¬∃ a : K, ∀ k, v k = a * m k := by
  rintro ⟨a, ha⟩
  have az := (mul_eq_zero.mp ((ha i).symm.trans vi)).resolve_right mi
  exact vj (by rw [ha j, az, zero_mul])

omit [FiniteDimensional K W] in
theorem afterReadout {Y : Type*} [AddCommGroup Y] [Module K Y]
    (p : V →ₗ[K] W) (g : V →ₗ[K] Y) (n k : ℕ)
    (full : 256*n ≤ finrank K (LinearMap.range p))
    (readout : finrank K (LinearMap.range g) ≤ 256*k) (gap : k < n) :
    256 ≤ finrank K ((LinearMap.ker g).map p) := by
  have a := p.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  have c := Retained.projectRank (LinearMap.ker g) p
  have d := Submodule.finrank_mono
    (show LinearMap.ker g ⊓ LinearMap.ker p ≤ LinearMap.ker p from inf_le_right)
  omega

theorem chunkGap (j n : ℕ) (size : 7 ≤ n) :
    (8*j+8*n-1)/11+1 < 8*j/11+n := by omega

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem simultaneousLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : V →ₗ[K] (ι → W)) (U : Submodule K V)
    (lift : ∀ i : ι, ∀ y : W, ∃ v ∈ U, ∀ j, T v j = if i = j then y else 0) :
    ∀ z, ∃ v ∈ U, T v = z := by
  intro z
  choose f h using fun i => lift i (z i)
  refine ⟨∑ i, f i, U.sum_mem fun i _ => (h i).1, ?_⟩
  ext j
  rw [map_sum, Finset.sum_apply]
  simp only [fun i => (h i).2 j, sum_ite_eq', mem_univ, ite_true]

theorem dropLoss (p q l b u e : ℝ) (old : p ≤ q+l+b) (split : l ≤ u+e) :
    p ≤ q+u+(b+e) := by linarith

end SuffixRank
