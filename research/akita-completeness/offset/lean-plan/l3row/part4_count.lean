import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw

/-! ## hr.md Lemma 3.2: `Pi3.rowGF` is the count over the supports of the colex cylinders `0..7`,
the signs and the digits, by row value -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows

/-! ### The packing map on the units -/

/-- The logical digit that physical coordinate `x` owns: the digit of a single, `a` for the
first coordinate of a pair and `b` for the second. -/
def lam (x : Fin 128) : Fin 128 :=
  ⟨if x.val / 16 = 0 then 4 * (x.val % 16)
    else if x.val / 16 < 4 then 4 * (x.val % 16) + x.val / 16
    else if x.val / 16 = 4 then 64 + 4 * (x.val % 16)
    else 64 + 4 * (x.val % 16) + x.val / 16 - 4, by split_ifs <;> omega⟩

theorem lam_bij : Function.Bijective lam := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, rfl⟩

theorem packN_xs (T : ℕ → ℤ) (u : Fin 32) : packN T (xs u).val = T (lam (xs u)).val := by
  fin_cases u <;> rfl

theorem packN_xa (T : ℕ → ℤ) (v : Fin 48) :
    packN T (xa v).val = T (lam (xa v)).val + T (lam (xb v)).val := by
  fin_cases v <;> rfl

theorem packN_xb (T : ℕ → ℤ) (v : Fin 48) :
    packN T (xb v).val = T (lam (xb v)).val - T (lam (xa v)).val := by
  fin_cases v <;> rfl

/-! ### The row value in physical coordinates -/

def sgnZ (b : Bool) : ℤ := if b then 1 else -1

/-- The signs of the mask from the signs of the physical coordinates. -/
def fsig (k : Fin 128) (σ : Fin 128 → Bool) (i : Fin 128) : Bool := σ (k - i) == decide (i ≤ k)

theorem fsig_bij (k : Fin 128) : Function.Bijective (fsig k) := by
  refine Finite.injective_iff_bijective.mp fun σ σ' h => funext fun x => ?_
  have h1 := congrFun h (k - x)
  simp only [fsig, sub_sub_cancel] at h1
  by_cases hd : k - x ≤ k <;> simpa [hd] using h1

theorem nega_fsig (k : Fin 128) (A : Finset (Fin 128)) (σ : Fin 128 → Bool) (s : Fin 128 → ℤ) :
    nega (maskOf A (fsig k σ)) s k = ∑ x, if k - x ∈ A then sgnZ (σ x) * s x else 0 := by
  unfold nega
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.subLeft_apply, maskOf, aligned, fsig, sub_sub_cancel, sgnZ]
  by_cases hA : k - x ∈ A <;> by_cases hd : k - x ≤ k <;> cases σ x <;> simp [hA, hd]

/-- The local data of the coordinates from hits, signs and logical digit codes. -/
def mkT (h σ : Fin 128 → Bool) (d : Fin 128 → Fin 16) (x : Fin 128) : Om := (h x, σ x, d (lam x))

theorem mkT_bij : Function.Bijective fun p : (Fin 128 → Bool) × (Fin 128 → Bool) ×
    (Fin 128 → Fin 16) => mkT p.1 p.2.1 p.2.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨h, σ, d⟩ ⟨h', σ', d'⟩ e
    have e1 : ∀ x, mkT h σ d x = mkT h' σ' d' x := fun x => congrFun e x
    simp only [mkT, Prod.mk.injEq] at e1
    refine Prod.ext (funext fun x => (e1 x).1) (Prod.ext (funext fun x => (e1 x).2.1)
      (funext fun j => ?_))
    obtain ⟨x, rfl⟩ := lam_bij.2 j
    exact (e1 x).2.2
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← mul_pow, ← mul_pow]

/-- Row value plus 16 per hit, in physical coordinates. -/
theorem expT_mkT (h σ : Fin 128 → Bool) (d : Fin 128 → Fin 16) :
    (expT (mkT h σ d) : ℤ) = ∑ x, if h x then
      16 + sgnZ (σ x) * pack128.pack (fun j => ((d j).val : ℤ) - 8) x else 0 := by
  have hp : ∀ x : Fin 128, pack128.pack (fun j => ((d j).val : ℤ) - 8) x =
      packN (ext fun j => ((d j).val : ℤ) - 8) x.val := fun _ => rfl
  simp only [hp]
  rw [sum_by_units, expT]
  push_cast
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    rw [packN_xs, ext_val]
    have hd := (d (lam (xs u))).isLt
    simp only [mkT, hN, e1, sgnZ]
    by_cases hh : h (xs u) = true <;> by_cases hs : σ (xs u) = true <;> simp [hh, hs] <;> omega
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [packN_xa, packN_xb, ext_val, ext_val]
    have hd := (d (lam (xa v))).isLt
    have hd' := (d (lam (xb v))).isLt
    simp only [mkT, hN, eA, eB, sgnZ]
    by_cases hh : h (xa v) = true <;> by_cases hs : σ (xa v) = true <;>
      by_cases hh' : h (xb v) = true <;> by_cases hs' : σ (xb v) = true <;>
      simp [hh, hs, hh', hs'] <;> omega

/-- The hits of the support `A` for coefficient `k`: coordinate `x` is hit by index `k - x`. -/
def hOf (k : Fin 128) (A : Finset (Fin 128)) (x : Fin 128) : Bool := decide (k - x ∈ A)

theorem hOf_bij (k : Fin 128) : Function.Bijective (hOf k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun A A' h => Finset.ext fun i => ?_, by simp⟩
  have h1 := congrFun h (k - i)
  simp only [hOf, sub_sub_cancel, decide_eq_decide] at h1
  exact h1

theorem sum_hOf {M : Type*} [AddCommMonoid M] (k : Fin 128) (A : Finset (Fin 128))
    (f : Fin 128 → M) : ∑ x, (if hOf k A x then f x else 0) = ∑ i ∈ A, f (k - i) := by
  rw [← Equiv.sum_comp (Equiv.subLeft k), ← sum_filter]
  simp only [hOf, Equiv.subLeft_apply, sub_sub_cancel, decide_eq_true_eq, filter_mem_eq_inter,
    univ_inter]

theorem hitsT_mkT (k : Fin 128) (A : Finset (Fin 128)) (σ : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) : hitsT (mkT (hOf k A) σ d) = #A := by
  have h := sum_hOf k A fun _ => (1 : ℕ)
  rw [sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact sum_congr rfl fun x _ => rfl

/-- The exponent of a row value: the value plus 496. -/
def vexp (k : Fin 128) (A : Finset (Fin 128)) (e : Fin 128 → Bool) (d : Fin 128 → Fin 16) : ℕ :=
  (nega (maskOf A e) (pack128.pack fun j => ((d j).val : ℤ) - 8) k + 496).toNat

theorem expT_eq_vexp (k : Fin 128) (A : Finset (Fin 128)) (hA : #A = 31) (σ : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) : expT (mkT (hOf k A) σ d) = vexp k A (fsig k σ) d := by
  have h1 := expT_mkT (hOf k A) σ d
  have h2 : ∀ x, (if hOf k A x then
      16 + sgnZ (σ x) * pack128.pack (fun j => ((d j).val : ℤ) - 8) x else 0) =
      (if hOf k A x then (16 : ℤ) else 0) +
        (if k - x ∈ A then sgnZ (σ x) * pack128.pack (fun j => ((d j).val : ℤ) - 8) x else 0) := by
    intro x
    by_cases hx : k - x ∈ A <;> simp [hOf, hx]
  have h16 : (#A • (16 : ℤ)) = 496 := by rw [hA]; rfl
  rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, ← nega_fsig, sum_hOf, sum_const, h16] at h1
  unfold vexp
  omega

/-! ### The cylinders -/

/-- Cylinder `c` of `Pi3`. -/
def cylN (c : ℕ) : Cyl := ⟨Pi3.cylFixed c, Pi3.cylA c, 31 - c⟩

theorem cylN_eq : (List.range 8).map cylN = cyls.take 8 := rfl

theorem cylN_card : ∀ c : Fin 8, #(cylN c.val).fixed = c.val := by decide +kernel

theorem cylN_ge : ∀ c : Fin 8, ∀ f ∈ Pi3.cylFixed c.val, Pi3.cylA c.val ≤ f := by decide +kernel

theorem mem_fixed (c : ℕ) (i : Fin 128) : i ∈ (cylN c).fixed ↔ i.val ∈ Pi3.cylFixed c := by
  unfold Cyl.fixed cylN
  rw [mem_filter]
  simp

theorem mem_free (c : ℕ) (i : Fin 128) : i ∈ (cylN c).free ↔ i.val < Pi3.cylA c := by
  unfold Cyl.free cylN
  rw [mem_filter]
  simp

theorem cyl_disj (c : Fin 8) {i : Fin 128} (hi : i ∈ (cylN c.val).fixed)
    (hi' : i ∈ (cylN c.val).free) : False := by
  rw [mem_fixed] at hi
  rw [mem_free] at hi'
  have := cylN_ge c i.val hi
  omega

theorem status_eq (c : ℕ) (k x : Fin 128) : Pi3.status c k.val x.val =
    if k - x ∈ (cylN c).fixed then 2 else if k - x ∈ (cylN c).free then 1 else 0 := by
  have hv : (k - x).val = (k.val + 128 - x.val) % 128 := by
    rw [Fin.val_sub]
    have := k.isLt
    have := x.isLt
    omega
  simp only [Pi3.status, mem_fixed, mem_free, hv]

theorem okT_iff (c : Fin 8) (k : Fin 128) (A : Finset (Fin 128)) (σ : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) :
    (okT c.val k.val (mkT (hOf k A) σ d) ∧ hitsT (mkT (hOf k A) σ d) = 31) ↔
      ∃ B ∈ (cylN c.val).free.powersetCard (cylN c.val).kk, (cylN c.val).fixed ∪ B = A := by
  have hdis : Disjoint (cylN c.val).fixed (cylN c.val).free := by
    rw [disjoint_left]
    exact fun i hi hi' => cyl_disj c hi hi'
  have hok : okT c.val k.val (mkT (hOf k A) σ d) ↔
      (cylN c.val).fixed ⊆ A ∧ A ⊆ (cylN c.val).fixed ∪ (cylN c.val).free := by
    unfold okT
    simp only [status_eq, mkT, okH, hOf, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_contra hn
        have := (h (k - i)).2
        simp only [sub_sub_cancel] at this
        exact this hn (by simp [hi])
      · have := (h (k - i)).1
        simp only [sub_sub_cancel] at this
        have h3 := this hi
        rw [mem_union]
        by_contra hn
        push Not at hn
        simp [hn.1, hn.2] at h3
    · rintro ⟨h1, h2⟩ x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases mem_union.mp (h2 hx) with h3 | h3
        · simp [h3]
        · by_cases h4 : k - x ∈ (cylN c.val).fixed <;> simp [h3, h4]
      · have h3 : k - x ∉ (cylN c.val).fixed := fun h3 => hx (h1 h3)
        by_cases h4 : k - x ∈ (cylN c.val).free <;> simp [h3, h4]
  rw [hok, hitsT_mkT]
  have hc := c.isLt
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨A \ (cylN c.val).fixed, mem_powersetCard.mpr ⟨fun i hi => ?_, ?_⟩,
      union_sdiff_of_subset h1⟩
    · rw [mem_sdiff] at hi
      rcases mem_union.mp (h2 hi.1) with h4 | h4
      · exact absurd h4 hi.2
      · exact h4
    · rw [card_sdiff_of_subset h1, h3, cylN_card]
      rfl
  · rintro ⟨B, hB, rfl⟩
    rw [mem_powersetCard] at hB
    refine ⟨⟨subset_union_left, union_subset_union_right hB.1⟩, ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hB.1), cylN_card, hB.2]
    show c.val + (31 - c.val) = 31
    omega

/-- **hr.md Lemma 3.2, the count.** The coefficient of `X^n` in `Pi3.rowGF` is the number of
supports in the colex cylinders `0..7`, sign patterns and digit vectors of a uniform-digit row
whose value at coefficient `k` is `n - 496`. -/
theorem rowGF_count (k : Fin 128) :
    Pi3.rowGF Pi3.cntU 16 k.val = ∑ c ∈ range 8,
      ∑ B ∈ (cylN c).free.powersetCard (cylN c).kk, ∑ e : Fin 128 → Bool,
        ∑ d : Fin 128 → Fin 16, X ^ vexp k ((cylN c).fixed ∪ B) e d := by
  unfold Pi3.rowGF
  refine sum_congr rfl fun c hc => ?_
  have hc8 : c < 8 := mem_range.mp hc
  rw [cylGF_eq, ← mkT_bij.sum_comp, Fintype.sum_prod_type, ← (hOf_bij k).sum_comp]
  have hinj : Set.InjOn (fun B => (cylN c).fixed ∪ B)
      ((cylN c).free.powersetCard (cylN c).kk : Set (Finset (Fin 128))) := by
    intro B hB B' hB' h
    have hdis : ∀ B ∈ (cylN c).free.powersetCard (cylN c).kk, Disjoint (cylN c).fixed B := by
      intro B hB
      rw [disjoint_left]
      exact fun i hi hi' => cyl_disj ⟨c, hc8⟩ hi ((mem_powersetCard.mp hB).1 hi')
    have e1 := (hdis B hB).sdiff_eq_right
    have e2 := (hdis B' hB').sdiff_eq_right
    have e3 := congrArg (· \ (cylN c).fixed) h
    simp only [union_sdiff_left] at e3
    rw [← e1, ← e2]
    exact e3
  refine Eq.trans ?_ (sum_image (f := fun A => ∑ e : Fin 128 → Bool, ∑ d : Fin 128 → Fin 16,
    (X : ℕ[X]) ^ vexp k A e d) hinj)
  have hfil : ((cylN c).free.powersetCard (cylN c).kk).image (fun B => (cylN c).fixed ∪ B) =
      univ.filter fun A : Finset (Fin 128) => ∃ B ∈ (cylN c).free.powersetCard (cylN c).kk,
        (cylN c).fixed ∪ B = A := by
    ext A
    simp only [mem_image, mem_filter, mem_univ, true_and]
  rw [hfil, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  by_cases hA : ∃ B ∈ (cylN c).free.powersetCard (cylN c).kk, (cylN c).fixed ∪ B = A
  · have hcard : #A = 31 := by
      have := (okT_iff ⟨c, hc8⟩ k A (fun _ => true) fun _ => 0).mpr hA
      rw [hitsT_mkT] at this
      exact this.2
    rw [ite_eq_left hA]
    refine Eq.trans ?_ ((fsig_bij k).sum_comp fun e => ∑ d : Fin 128 → Fin 16,
      (X : ℕ[X]) ^ vexp k A e d)
    refine sum_congr rfl fun σ _ => sum_congr rfl fun d _ => ?_
    rw [ite_eq_left ((okT_iff ⟨c, hc8⟩ k A σ d).mpr hA), expT_eq_vexp k A hcard]
  · rw [ite_eq_right hA]
    refine sum_eq_zero fun σ _ => sum_eq_zero fun d _ => ?_
    exact ite_eq_right fun h => hA ((okT_iff ⟨c, hc8⟩ k A σ d).mp h)

end L3Row
