import Mathlib.Combinatorics.Colex
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring

open Finset
noncomputable section

namespace AkitaOriginal.Avoidance

variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

def miss (a : Finset I) (i : I) : ℝ :=
  if i ∈ a then 0 else 1

def cylinder (w : Ω → ℝ) (a : Ω → Finset I) (s : Finset I) (ρ : ℝ) : Prop :=
  ∀ t ⊆ s, ∑ x, w x * ∏ i ∈ t, miss (a x) i ≤ ρ ^ t.card

theorem product_le {w : Ω → ℝ} {a : Ω → Finset I} {s : Finset I} {ρ : ℝ}
    (c : cylinder w a s ρ) (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∑ x, w x * ∏ i ∈ s, (u i * miss (a x) i + v i) ≤
      ∏ i ∈ s, (u i * ρ + v i) := by
  simp only [prod_add, prod_mul_distrib, prod_const, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro t ht
  have hn : 0 ≤ (∏ i ∈ t, u i) * ∏ i ∈ s \ t, v i :=
    mul_nonneg (prod_nonneg fun i _ => hu i) (prod_nonneg fun i _ => hv i)
  have h := mul_le_mul_of_nonneg_left (c t (mem_powerset.mp ht)) hn
  rw [Finset.mul_sum] at h
  convert h using 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

def step (ρ : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ρ * f k + (1 - ρ) * f (k+1)

def count (a : Finset I) (k : I → ℕ) (i : I) : ℕ :=
  if i ∈ a then k i + 1 else k i

def moment (w : Ω → ℝ) (a : Ω → Finset I) (s : Finset I)
    (f : ℕ → ℝ) : ℕ → (I → ℕ) → ℝ
  | 0, k => ∏ i ∈ s, f (k i)
  | n+1, k => ∑ x, w x * moment w a s f n (count (a x) k)

def independent (ρ : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => step ρ (independent ρ f n)

theorem step_le {w : Ω → ℝ} {a : Ω → Finset I} {s : Finset I} {ρ : ℝ}
    (c : cylinder w a s ρ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f)
    (k : I → ℕ) : ∑ x, w x * ∏ i ∈ s, f (count (a x) k i) ≤
      ∏ i ∈ s, step ρ f (k i) := by
  let u := fun i => f (k i) - f (k i + 1)
  let v := fun i => f (k i + 1)
  have hu (i : I) : 0 ≤ u i := sub_nonneg.mpr (hm (Nat.le_succ _))
  have h := product_le c u v hu (fun i => hf (k i + 1))
  convert h using 1
  · refine Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ a x <;> simp [u, v, count, miss, h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [u, v, step]
    ring

theorem valid {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f) (n : ℕ) :
    (∀ k, 0 ≤ independent ρ f n k) ∧ Antitone (independent ρ f n) := by
  induction n with
  | zero => exact ⟨hf, hm⟩
  | succ n ih =>
    have h := sub_nonneg.mpr hρ'
    exact ⟨fun k => add_nonneg (mul_nonneg hρ (ih.1 k)) (mul_nonneg h (ih.1 (k+1))),
      fun _ _ hle => add_le_add (mul_le_mul_of_nonneg_left (ih.2 hle) hρ)
        (mul_le_mul_of_nonneg_left (ih.2 (Nat.succ_le_succ hle)) h)⟩

theorem moment_le {w : Ω → ℝ} {a : Ω → Finset I} {s : Finset I} {ρ : ℝ}
    (c : cylinder w a s ρ) (hw : ∀ x, 0 ≤ w x)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f)
    (n : ℕ) (k : I → ℕ) :
    moment w a s f n k ≤ ∏ i ∈ s, independent ρ f n (k i) := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨hx, hy⟩ := valid hρ hρ' hf hm n
    refine le_trans ?_ (step_le c hx hy k)
    rw [moment]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ih (count (a x) k)) (hw x)

theorem flat {w : Ω → ℝ} {a : Ω → Finset I} {s : Finset I} {ρ : ℝ}
    (c : cylinder w a s ρ) (hw : ∀ x, 0 ≤ w x) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f) (n : ℕ) :
    moment w a s f n (fun _ => 0) ≤ independent ρ f n 0 ^ s.card := by
  simpa only [prod_const] using moment_le c hw hρ hρ' hf hm n (fun _ => 0)

def initial (F : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ F, ∀ y : Finset ℕ, y.card = x.card → toColex y ≤ toColex x → y ∈ F

theorem last_least_hit {F : Finset (Finset ℕ)} (hF : initial F)
    {s t : Finset ℕ} (h : s.card = t.card)
    (hs : ∀ i ∈ s \ t, ∀ j ∈ t \ s, i ≤ j) :
    (F.filter fun x => Disjoint x s).card ≤ (F.filter fun x => Disjoint x t).card := by
  let e := equivOfCardEq (card_sdiff_comm h.symm)
  let f (i : ℕ) := if hi : i ∈ t \ s then (e ⟨i, hi⟩).val else i
  have hm (i : ℕ) (hi : i ∉ s) : f i ∉ t := by
    dsimp [f]
    split
    · exact (mem_sdiff.mp (e _).property).2
    · rename_i hn
      exact fun ht => hn (mem_sdiff.mpr ⟨ht, hi⟩)
  have inj (i j : ℕ) (hi : i ∉ s) (hj : j ∉ s) (he : f i = f j) : i = j := by
    dsimp [f] at he
    split at he <;> split at he
    · exact congrArg Subtype.val (e.injective (Subtype.ext he))
    · exact (hj (he ▸ (mem_sdiff.mp (e _).property).1)).elim
    · exact (hi (he.symm ▸ (mem_sdiff.mp (e _).property).1)).elim
    · exact he
  have sub (x y : Finset ℕ) (hx : Disjoint x s) (hy : Disjoint y s)
      (he : x.image f = y.image f) : x ⊆ y := by
    intro i hi
    have hmem := Finset.mem_image_of_mem f hi
    rw [he] at hmem
    obtain ⟨j, hj, eq⟩ := mem_image.mp hmem
    exact inj j i (disjoint_left.mp hy hj) (disjoint_left.mp hx hi) eq ▸ hj
  refine card_le_card_of_injOn (fun x => x.image f) ?_ ?_
  · intro x hx
    obtain ⟨hxf, hd⟩ := mem_filter.mp hx
    have hcard : (x.image f).card = x.card :=
      card_image_of_injOn fun i hi j hj => inj i j (disjoint_left.mp hd hi) (disjoint_left.mp hd hj)
    have ht : Disjoint (x.image f) t := by
      refine disjoint_left.mpr ?_
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact hm j (disjoint_left.mp hd hj)
    refine mem_filter.mpr ⟨hF x hxf _ hcard ?_, ht⟩
    apply Finset.Colex.toColex_le_toColex.mpr
    intro i hi hix
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_cases hjs : j ∈ t \ s
    · refine ⟨j, hj, fun h' => disjoint_left.mp ht h' (mem_sdiff.mp hjs).1, ?_⟩
      rw [show f j = _ from dite_eq_left hjs]
      exact hs _ (e _).property _ hjs
    · exact (hix (by simpa only [f, dite_eq_right hjs] using hj)).elim
  · intro x hx y hy he
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    exact Subset.antisymm (sub x y a b he) (sub y x b a he.symm)

theorem miss_prod (s x : Finset ℕ) :
    ∏ i ∈ s, miss x i = if Disjoint x s then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun i hi => ite_eq_right (disjoint_left.mp h.symm hi)
  · rename_i h
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h
    exact prod_eq_zero hi' (ite_eq_left hi)

theorem prefix_cylinder {F : Finset (Finset ℕ)} (hF : initial F)
    {b : ℕ} {ρ : ℝ}
    (H : ∀ j ≤ b, ((F.filter fun x => Disjoint x (Ico (b-j) b)).card : ℝ) / F.card ≤ ρ ^ j) :
    cylinder (fun _ : ↥F => (F.card : ℝ)⁻¹) Subtype.val (range b) ρ := by
  intro s hs
  have hk := card_le_card hs
  rw [card_range] at hk
  have hcard : s.card = (Ico (b-s.card) b).card := by
    rw [Nat.card_Ico]
    omega
  have h := last_least_hit hF hcard (by
    intro i hi j hj
    obtain ⟨him, hie⟩ := mem_sdiff.mp hi
    have hx := mem_range.mp (hs him)
    have hy := (mem_Ico.mp (mem_sdiff.mp hj).1).1
    rw [mem_Ico] at hie
    omega)
  rw [← Finset.mul_sum, ← Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun x => ∏ i ∈ s, miss x i)]
  simp only [miss_prod, Finset.sum_boole, ← div_eq_inv_mul]
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _))
    (H _ hk)

theorem colex_bound {F : Finset (Finset ℕ)} (hF : initial F)
    {b : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (H : ∀ j ≤ b, ((F.filter fun x => Disjoint x (Ico (b-j) b)).card : ℝ) / F.card ≤ ρ ^ j)
    (s : Finset ℕ) (hs : s ⊆ range b)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f) (n : ℕ) :
    moment (fun _ : ↥F => (F.card : ℝ)⁻¹) Subtype.val s f n (fun _ => 0) ≤
      independent ρ f n 0 ^ s.card :=
  flat (fun t ht => prefix_cylinder hF H t (ht.trans hs))
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hρ hρ' hf hm n

end AkitaOriginal.Avoidance
