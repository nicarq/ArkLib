import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

noncomputable section

namespace AkitaOriginal.Stock.Shear

variable {A : Type} [Fintype A]

def mass (f : A → ℝ) := Real.sqrt (∑ x, f x ^ 2)

theorem mass_sq (f : A → ℝ) : mass f ^ 2 = ∑ x, f x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem mass_nonneg (f : A → ℝ) : 0 ≤ mass f := Real.sqrt_nonneg _

theorem mass_zero {f : A → ℝ} (h : mass f = 0) (x : A) : f x = 0 := by
  have e := (mass_sq f).symm
  rw [h, zero_pow (by decide : 2 ≠ 0)] at e
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp e x
    (mem_univ _))

variable [AddCommGroup A]

def corr (f : A → ℝ) (x : A) := mass fun y => f y * f (y + x)

private theorem translate (f : A → ℝ) (x : A) : ∑ y, f (x + y) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl

theorem corr_unit {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1) :
    ∑ x, corr f x ^ 2 = 1 := by
  simp only [corr, mass_sq, mul_pow]
  rw [sum_comm]
  simp_rw [← mul_sum, translate (fun x => f x ^ 2), hf, mul_one]
  exact hf

theorem corr_origin {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1) : corr f 0 ≠ 0 := by
  intro h
  have e (x : A) : f x ^ 2 = 0 := by
    simpa [sq] using mass_zero (f := fun y => f y * f (y + 0)) h x
  simp [e] at hf

private def meanShift (f : A → ℝ) (x : A) := ∑ y, f y ^ 2 * f (y + x)

private theorem meanShift_bound {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1) (x : A) :
    meanShift f x ≤ corr f x := by
  have h := sum_mul_sq_le_sq_mul_sq univ f (fun y => f y * f (y + x))
  rw [hf, one_mul, ← mass_sq] at h
  simp_rw [← mul_assoc, ← sq] at h
  exact le_of_sq_le_sq h (mass_nonneg _)

private theorem meanShift_total {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1) :
    ∑ x, meanShift f x = ∑ x, f x := by
  unfold meanShift
  rw [sum_comm]
  simp_rw [← mul_sum, translate, ← sum_mul, hf, one_mul]

theorem corr_total {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1) :
    ∑ x, f x ≤ ∑ x, corr f x :=
  (meanShift_total hf).symm.le.trans (sum_le_sum fun x _ => meanShift_bound hf x)

private theorem shift_eq {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1)
    (he : ∑ x, f x = ∑ x, corr f x) (x y : A) (hy : f y ≠ 0) :
    f (y + x) = corr f x := by
  have m : meanShift f x = corr f x :=
    (sum_eq_sum_iff_of_le fun u _ => meanShift_bound hf u).mp
      ((meanShift_total hf).trans he) x (mem_univ _)
  have zero : ∑ t, (f t * (f (t + x) - corr f x)) ^ 2 = 0 := by
    calc
      _ = ∑ t, ((f t * f (t + x)) ^ 2 - 2 * corr f x * (f t ^ 2 * f (t + x)) +
          corr f x ^ 2 * f t ^ 2) := by
            exact sum_congr rfl fun t _ => by ring
      _ = 0 := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hf, ← mass_sq]
        change corr f x ^ 2 - 2 * corr f x * meanShift f x + corr f x ^ 2 * 1 = 0
        rw [m]
        ring
  have z := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp zero y (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp z)).resolve_left hy)

private theorem structure_of_equal {f : A → ℝ} (hf : ∑ x, f x ^ 2 = 1)
    (he : ∑ x, f x = ∑ x, corr f x) (h0 : f 0 ≠ 0) :
    (∀ x y : A, f y ≠ 0 → f (x + y) = f x) ∧ ∑ x, f x * f 0 = 1 := by
  have hs (x y : A) (hy : f y ≠ 0) : f (x + y) = f x := by
    rw [add_comm, shift_eq hf he x y hy, ← shift_eq hf he x 0 h0, zero_add]
  refine ⟨hs, ?_⟩
  refine (sum_congr rfl fun x _ => ?_).trans hf
  by_cases hx : f x = 0
  · simp [hx]
  · have a := hs 0 x hx
    rw [zero_add] at a
    rw [a, sq]

omit [Fintype A] in
private theorem shear_pointwise {f : A → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x y : A, f y ≠ 0 → f (x + y) = f x) (a : ℕ) (x y : A) :
    f x * f y ≤ f (x + a • y) * f 0 := by
  by_cases hy : f y = 0
  · rw [hy, mul_zero]
    exact mul_nonneg (hf _) (hf _)
  have t (b : ℕ) : f (x + b • y) = f x := by
    induction b with
    | zero => simp
    | succ b ih => rw [succ_nsmul, ← add_assoc, hs _ _ hy, ih]
  have e := hs 0 y hy
  rw [zero_add] at e
  rw [t, e]

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
  {U : Type} [Fintype U] [AddCommGroup U]

abbrev Family (V : I → Type) := ∀ i, V i → ℝ

def units (V : I → Type) [∀ i, Fintype (V i)] : Set (Family V) :=
  {f | (∀ i x, 0 ≤ f i x) ∧ ∀ i, ∑ x, f i x ^ 2 = 1}

omit [Fintype I] in
private theorem compact_units (V : I → Type) [∀ i, Fintype (V i)] :
    IsCompact (units V) := by
  have eq : units V = Set.Icc (0 : Family V) (fun _ _ => 1) ∩
      ⋂ i, {f : Family V | ∑ x, f i x ^ 2 = 1} := by
    ext f
    simp only [units, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter]
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    intro i x
    have b := single_le_sum (f := fun y => f i y ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ x)
    rw [h.2] at b
    change f i x ≤ 1
    nlinarith
  rw [eq]
  refine isCompact_Icc.inter_right (isClosed_iInter fun i => ?_)
  exact isClosed_eq (by fun_prop) continuous_const

def total (f : Family V) := ∑ i, ∑ x, f i x

variable [∀ i, AddCommGroup (V i)] (L : ∀ i, U →+ V i)

def objective (f : Family V) := ∑ x, ∏ i, f i (L i x)

private def extremal (f : Family V) : Prop :=
  f ∈ units V ∧ (∀ g ∈ units V, objective L g ≤ objective L f) ∧
  ∀ g ∈ units V, objective L g = objective L f → total g ≤ total f

private theorem exists_extremal (hne : (units V).Nonempty) : ∃ f, extremal L f := by
  have h := compact_units V
  have hc : Continuous (objective L) := by unfold objective; fun_prop
  obtain ⟨g, hg, hmax⟩ := h.exists_isMaxOn hne hc.continuousOn
  have hS := h.inter_right (isClosed_eq hc (continuous_const (y := objective L g)))
  have ht : Continuous (total (V := V)) := by unfold total; fun_prop
  obtain ⟨f, ⟨hf, he⟩, hsum⟩ := hS.exists_isMaxOn ⟨g, hg, rfl⟩ ht.continuousOn
  change objective L f = objective L g at he
  exact ⟨f, hf, fun _ hu => (hmax hu).trans_eq he.symm, fun _ hu e => hsum ⟨hu, e.trans he⟩⟩

omit [∀ i, Fintype (V i)] in
private theorem objective_nonneg {f : Family V} (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ objective L f := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hf _ _

private theorem objective_vanish {f : Family V} {i : I} (h : mass (f i) = 0) :
    objective L f = 0 :=
  sum_eq_zero fun _ _ => prod_eq_zero (mem_univ i) (mass_zero h _)

private theorem normalize {f : Family V} (hf : ∀ i x, 0 ≤ f i x)
    (hp : ∀ i, 0 < mass (f i)) :
    ∃ g ∈ units V, objective L f = objective L g * ∏ i, mass (f i) := by
  let g : Family V := fun i x => f i x / mass (f i)
  refine ⟨g, ⟨fun i x => div_nonneg (hf i x) (hp i).le, ?_⟩, ?_⟩
  · intro i
    simp only [g, div_eq_mul_inv, mul_pow, ← sum_mul, inv_pow]
    rw [← mass_sq, mul_inv_cancel₀ (pow_ne_zero _ (hp i).ne')]
  · unfold objective
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (div_mul_cancel₀ _ (hp i).ne').symm

private theorem scale_bound {g : Family V} (hg : extremal L g)
    {f : Family V} (hf : ∀ i x, 0 ≤ f i x) :
    objective L f ≤ objective L g * ∏ i, mass (f i) := by
  by_cases hp : ∀ i, 0 < mass (f i)
  · obtain ⟨v, hv, he⟩ := normalize L hf hp
    rw [he]
    exact mul_le_mul_of_nonneg_right (hg.2.1 v hv)
      (prod_nonneg fun _ _ => mass_nonneg _)
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  have h := hi.antisymm (mass_nonneg _)
  rw [objective_vanish L h, prod_eq_zero (mem_univ i) h, mul_zero]

private def autocorr (f : Family V) : Family V := fun i => corr (f i)

private theorem double_bound {f : Family V} (h : extremal L f) :
    objective L f ^ 2 ≤ objective L f * objective L (autocorr f) := by
  let F (x : U) := ∏ i, f i (L i x)
  calc
    _ = ∑ y, ∑ x, F x * F (x + y) := by
      rw [sum_comm]
      simp_rw [← mul_sum, translate, ← sum_mul]
      exact sq _
    _ ≤ ∑ y, objective L f * ∏ i, corr (f i) (L i y) := by
      apply sum_le_sum
      intro y _
      simp only [F, ← prod_mul_distrib, map_add]
      exact scale_bound L h (f := fun i t => f i t * f i (t + L i y))
        (fun i t => mul_nonneg (h.1.1 i t) (h.1.1 i _))
    _ = _ := (mul_sum _ _ _).symm

private theorem corr_extremal {f : Family V} (h : extremal L f) :
    extremal L (autocorr f) ∧ ∀ i, ∑ x, f i x = ∑ x, corr (f i) x := by
  have hu : autocorr f ∈ units V :=
    ⟨fun _ _ => mass_nonneg _, fun i => corr_unit (h.1.2 i)⟩
  have hmax : objective L (autocorr f) = objective L f := by
    refine le_antisymm (h.2.1 _ hu) ?_
    rcases (objective_nonneg L h.1.1).eq_or_lt with he | hp
    · exact he.ge.trans (objective_nonneg L hu.1)
    have hb := double_bound L h
    rw [sq] at hb
    exact le_of_mul_le_mul_left hb hp
  have hle (i : I) (_ : i ∈ univ) : ∑ x, f i x ≤ ∑ x, autocorr f i x :=
    corr_total (h.1.2 i)
  have e := (h.2.2 _ hu hmax).antisymm (sum_le_sum hle)
  exact ⟨⟨hu, fun v hv => (h.2.1 v hv).trans_eq hmax.symm, fun v hv a =>
    (h.2.2 v hv (a.trans hmax)).trans_eq e.symm⟩,
    fun i => (sum_eq_sum_iff_of_le hle).mp e.symm i (mem_univ _)⟩

private theorem image_bound {B : Type} [Fintype B] [AddCommGroup B]
    (T : A →+ B) (R : Finset B) (hr : ∀ r ∈ R, ∃ x, T x = r)
    (H : B → ℝ) (hH : ∀ z, 0 ≤ H z) :
    (#R : ℝ) * (∑ x, H (T x)) ≤ Fintype.card A * (∑ z, H z) := by
  calc
    _ = ∑ r ∈ R, ∑ x, H (T x + r) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun r h => ?_
      obtain ⟨t, rfl⟩ := hr r h
      exact Fintype.sum_equiv (Equiv.subRight t) _ _
        (fun x => by simp [Equiv.subRight_apply])
    _ ≤ ∑ _x : A, ∑ z, H z := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      exact (sum_le_univ_sum_of_nonneg fun z => hH (T x + z)).trans_eq (translate H (T x))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

def pairMap (a : I → ℕ) : U × U →+ (∀ i, V i) where
  toFun p i := L i p.1 + a i • L i p.2
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp [smul_add, add_add_add_comm]

variable (a : I → ℕ) (R : Finset (∀ i, V i))

private theorem extremal_bound {f : Family V} (hf : extremal L f)
    (hr : ∀ r ∈ R, ∃ p, pairMap L a p = r) :
    (#R : ℝ) * objective L f ^ 2 ≤ (Fintype.card U : ℝ) ^ 2 := by
  classical
  let g := autocorr f
  obtain ⟨hg, _⟩ := corr_extremal L hf
  have hstruct (i : I) := structure_of_equal (hg.1.2 i)
    ((corr_extremal L hg).2 i) (corr_origin (hf.1.2 i))
  let H (z : ∀ i, V i) := ∏ i, g i (z i) * g i 0
  have hH (z) : 0 ≤ H z := prod_nonneg fun i _ => mul_nonneg (hg.1.1 i _) (hg.1.1 i _)
  have hsum : ∑ z, H z = 1 := by
    unfold H
    rw [← Fintype.prod_sum (fun i x => g i x * g i 0)]
    exact prod_eq_one fun i _ => (hstruct i).2
  have hcomp : objective L g ^ 2 ≤ ∑ p, H (pairMap L a p) := by
    unfold objective
    rw [sq, sum_mul, Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => mul_nonneg (hg.1.1 i _) (hg.1.1 i _))
      fun i _ => shear_pointwise (hg.1.1 i) (hstruct i).1 (a i) (L i x) (L i y)
  have hbound := image_bound (pairMap L a) R hr H hH
  rw [hsum, mul_one, Fintype.card_prod, Nat.cast_mul, ← sq] at hbound
  have hl : objective L f ≤ objective L g := hg.2.1 _ hf.1
  have hu := (sq_le_sq₀ (objective_nonneg L hf.1.1) (objective_nonneg L hg.1.1)).mpr hl
  exact (mul_le_mul_of_nonneg_left (hu.trans hcomp) (by positivity)).trans hbound

theorem image_comparison (hr : ∀ r ∈ R, ∃ p, pairMap L a p = r)
    (f : Family V) (hf : ∀ i x, 0 ≤ f i x) :
    (#R : ℝ) * (∑ x, ∏ i, f i (L i x)) ^ 2 ≤
      (Fintype.card U : ℝ) ^ 2 * ∏ i, ∑ t, f i t ^ 2 := by
  change (#R : ℝ) * objective L f ^ 2 ≤ _
  by_cases hp : ∀ i, 0 < mass (f i)
  · obtain ⟨v, hv, he⟩ := normalize L hf hp
    obtain ⟨g, hg⟩ := exists_extremal L ⟨v, hv⟩
    have hl := (sq_le_sq₀ (objective_nonneg L hv.1) (objective_nonneg L hg.1.1)).mpr
      (hg.2.1 v hv)
    have hb := (mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ #R)).trans
      (extremal_bound L a R hg hr)
    rw [he, mul_pow, ← mul_assoc, ← prod_pow]
    simp_rw [mass_sq]
    exact mul_le_mul_of_nonneg_right hb (prod_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  rw [objective_vanish L (hi.antisymm (mass_nonneg _)), zero_pow (by decide : 2 ≠ 0),
    mul_zero]
  exact mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem affine_image_comparison (hr : ∀ r ∈ R, ∃ p, pairMap L a p = r)
    (b : ∀ i, V i) (f : Family V) (hf : ∀ i x, 0 ≤ f i x) :
    (#R : ℝ) * (∑ x, ∏ i, f i (b i + L i x)) ^ 2 ≤
      (Fintype.card U : ℝ) ^ 2 * ∏ i, ∑ t, f i t ^ 2 := by
  have h := image_comparison L a R hr (fun i x => f i (b i + x)) (fun i _ => hf i _)
  exact h.trans_eq (congrArg (fun r => (Fintype.card U : ℝ) ^ 2 * r)
    (prod_congr rfl fun i _ => translate (fun x => f i x ^ 2) (b i)))

theorem affine_comparison (hs : Function.Surjective (pairMap L a)) (b : ∀ i, V i)
    (f : Family V) (hf : ∀ i x, 0 ≤ f i x) :
    ((∑ x, ∏ i, f i (b i + L i x)) / (Fintype.card U : ℝ)) ^ 2 ≤
      ∏ i, (∑ t, f i t ^ 2) / (Fintype.card (V i) : ℝ) := by
  classical
  have h := affine_image_comparison L a univ (fun r _ => hs r) b f hf
  rw [card_univ, Fintype.card_pi, Nat.cast_prod, mul_comm, mul_comm
    ((Fintype.card U : ℝ) ^ 2)] at h
  rw [div_pow, prod_div_distrib, div_le_div_iff₀ (by positivity) (by positivity)]
  exact h


def subgroup_bound (K : ℝ) : Prop :=
  ∀ H : Finset U, 0 ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) →
    ∀ S : ∀ i, Finset (V i), (∀ x ∈ H, ∀ i, L i x ∈ S i) →
      (#H : ℝ) ^ 2 ≤ K * ∏ i, (#(S i) : ℝ)

private theorem subgroup_extremal {K : ℝ} (hk : subgroup_bound L K)
    {f : Family V} (hf : extremal L f) : objective L f ^ 2 ≤ K := by
  classical
  let g := autocorr f
  obtain ⟨hg, _⟩ := corr_extremal L hf
  have hstruct (i : I) := structure_of_equal (hg.1.2 i)
    ((corr_extremal L hg).2 i) (corr_origin (hf.1.2 i))
  let H := univ.filter fun x => ∀ i, g i (L i x) ≠ 0
  let S (i : I) := univ.filter fun t => g i t ≠ 0
  have hm (x : U) : x ∈ H ↔ ∀ i, g i (L i x) ≠ 0 := by simp [H]
  have hzero : 0 ∈ H := (hm _).mpr fun i => by
    rw [map_zero]
    exact corr_origin (hf.1.2 i)
  have hplus (x : U) (hx : x ∈ H) (y : U) (hy : y ∈ H) : x + y ∈ H := by
    apply (hm _).mpr
    intro i
    rw [map_add]
    change autocorr f i _ ≠ 0
    rw [(hstruct i).1 _ _ ((hm _).mp hy i)]
    exact (hm _).mp hx i
  have hs (x : U) (hx : x ∈ H) (i : I) : L i x ∈ S i :=
    mem_filter.mpr ⟨mem_univ _, (hm _).mp hx i⟩
  have hval (i : I) (x : V i) (hx : x ∈ S i) : g i x = g i 0 := by
    simpa using (hstruct i).1 0 x (mem_filter.mp hx).2
  have hr (i : I) : (#(S i) : ℝ) * g i 0 ^ 2 = 1 := by
    calc
      _ = ∑ _x ∈ S i, g i 0 ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ S i, g i x ^ 2 := sum_congr rfl fun x hx => by rw [hval i x hx]
      _ = ∑ x, g i x ^ 2 := by
        refine sum_subset (subset_univ _) fun x hx hn => ?_
        have hz : g i x = 0 := by simpa [S] using hn
        rw [hz, zero_pow (by decide : 2 ≠ 0)]
      _ = 1 := hg.1.2 i
  have ho : objective L g = (#H : ℝ) * ∏ i, g i 0 := by
    calc
      _ = ∑ x ∈ H, ∏ i, g i (L i x) := by
        refine (sum_subset (subset_univ _) fun x hx hn => ?_).symm
        rw [hm] at hn
        push Not at hn
        obtain ⟨i, hi⟩ := hn
        exact prod_eq_zero (mem_univ i) hi
      _ = ∑ _x ∈ H, ∏ i, g i 0 :=
        sum_congr rfl fun x hx => prod_congr rfl fun i _ => hval i _ (hs x hx i)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hl : objective L f ≤ objective L g := hg.2.1 _ hf.1
  have hu := (sq_le_sq₀ (objective_nonneg L hf.1.1) (objective_nonneg L hg.1.1)).mpr hl
  refine hu.trans ?_
  rw [ho, mul_pow]
  refine (mul_le_mul_of_nonneg_right (hk H hzero hplus S hs) (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← prod_pow, ← prod_mul_distrib, prod_eq_one (fun i _ => hr i), mul_one]

theorem subgroup_comparison {K : ℝ} (hk : subgroup_bound L K)
    (f : Family V) (hf : ∀ i x, 0 ≤ f i x) :
    objective L f ^ 2 ≤ K * ∏ i, ∑ t, f i t ^ 2 := by
  by_cases hp : ∀ i, 0 < mass (f i)
  · obtain ⟨v, hv, he⟩ := normalize L hf hp
    obtain ⟨g, hg⟩ := exists_extremal L ⟨v, hv⟩
    have hl := (sq_le_sq₀ (objective_nonneg L hv.1) (objective_nonneg L hg.1.1)).mpr
      (hg.2.1 v hv)
    rw [he, mul_pow, ← prod_pow]
    simp_rw [mass_sq]
    exact mul_le_mul_of_nonneg_right (hl.trans (subgroup_extremal L hk hg))
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  have h := hi.antisymm (mass_nonneg _)
  have e : ∑ t, f i t ^ 2 = 0 := by rw [← mass_sq, h]; norm_num
  rw [objective_vanish L h, prod_eq_zero (mem_univ i) e, mul_zero]
  norm_num

theorem sharp (K : ℝ) : subgroup_bound L K ↔
    ∀ f : Family V, (∀ i x, 0 ≤ f i x) →
      objective L f ^ 2 ≤ K * ∏ i, ∑ t, f i t ^ 2 := by
  classical
  refine ⟨fun h => subgroup_comparison L h, ?_⟩
  intro h H _ _ S hs
  let f : Family V := fun i x => if x ∈ S i then 1 else 0
  have hn (i : I) (x : V i) : 0 ≤ f i x := by unfold f; split <;> norm_num
  have hsum (i : I) : ∑ x, f i x ^ 2 = (#(S i) : ℝ) := by
    simp [f, ite_pow]
  have hbound : (#H : ℝ) ≤ objective L f := by
    calc
      _ = ∑ _x ∈ H, (1 : ℝ) := by simp
      _ = ∑ x ∈ H, ∏ i, f i (L i x) := by
        refine sum_congr rfl fun x hx => (prod_eq_one fun i _ => ?_).symm
        exact ite_eq_left (hs x hx i)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun x => prod_nonneg fun i _ => hn i _
  have hr := h f hn
  simp_rw [hsum] at hr
  exact ((sq_le_sq₀ (by positivity) (objective_nonneg L hn)).mpr hbound).trans hr

end AkitaOriginal.Stock.Shear
