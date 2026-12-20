import Mathlib

open Finset

namespace AkitaBudget

open scoped Classical

variable {Ω Ω' Λ κ κ' : Type*} [Fintype Ω] [Fintype Ω'] [Fintype Λ]

/-- Increasing convex order between two finite weighted laws: `X` under the weights `p` is
below `y` under the weights `r`. -/
def IcxLE (p X : Ω → ℝ) (r y : Λ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g → Monotone g →
    ∑ ω, p ω * g (X ω) ≤ ∑ l, r l * g (y l)

/-- The law of `X` given the value of `Z` is below `y` under `r` in increasing convex order.
Both sides are multiplied by the weight of the event `Z = Z ω₀`, so an event of weight zero
asks nothing when the weights are nonnegative. -/
def CondIcxLE (p : Ω → ℝ) (Z : Ω → κ) (X : Ω → ℝ) (r y : Λ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g → Monotone g → ∀ ω₀,
    ∑ ω with Z ω = Z ω₀, p ω * g (X ω) ≤
      (∑ ω with Z ω = Z ω₀, p ω) * ∑ l, r l * g (y l)

/-- `smooth r y g s` is the mean of `g (s + Y)` for one reference cell `Y`. -/
def smooth (r y : Λ → ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ := ∑ l, r l * g (s + y l)

/-- `iid r y n c s` is the mean of `c (s + Y₁ + ⋯ + Yₙ)` for independent reference cells. -/
def iid (r y : Λ → ℝ) (n : ℕ) (c : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ l : Fin n → Λ, (∏ i, r (l i)) * c (s + ∑ i, y (l i))

theorem shift_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (s : ℝ) :
    ConvexOn ℝ Set.univ fun x ↦ g (s + x) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have h := hg.2 (Set.mem_univ (s + x)) (Set.mem_univ (s + z)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [show s + (a * x + b * z) = a * (s + x) + b * (s + z) by linear_combination (-s) * hab]

theorem scale_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (k : ℝ) :
    ConvexOn ℝ Set.univ fun x ↦ g (k * x) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have h := hg.2 (Set.mem_univ (k * x)) (Set.mem_univ (k * z)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [show k * (a * x + b * z) = a * (k * x) + b * (k * z) by ring]

theorem smooth_convex {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ Set.univ (smooth r y g) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  simp only [smooth, smul_eq_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ ↦ ?_
  have h := hg.2 (Set.mem_univ (s + y l)) (Set.mem_univ (t + y l)) ha hb hab
  simp only [smul_eq_mul] at h
  rw [show a * s + b * t + y l = a * (s + y l) + b * (t + y l) by
    linear_combination (-(y l)) * hab]
  calc r l * g (a * (s + y l) + b * (t + y l))
      ≤ r l * (a * g (s + y l) + b * g (t + y l)) := mul_le_mul_of_nonneg_left h (hr l)
    _ = _ := by ring

theorem smooth_mono {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) {g : ℝ → ℝ} (hm : Monotone g) :
    Monotone (smooth r y g) := fun _ _ hst ↦
  sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hm (by linarith)) (hr l)

theorem iid_zero (r y : Λ → ℝ) (c : ℝ → ℝ) : iid r y 0 c = c := by
  funext s
  simp [iid]

theorem iid_succ (r y : Λ → ℝ) (n : ℕ) (c : ℝ → ℝ) :
    iid r y (n + 1) c = iid r y n (smooth r y c) := by
  funext s
  unfold iid smooth
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Λ).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rw [show s + (y a + ∑ i, y (l i)) = s + ∑ i, y (l i) + y a by ring]
  ring

theorem iid_convex_mono {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) (n : ℕ) {c : ℝ → ℝ}
    (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ConvexOn ℝ Set.univ (iid r y n c) ∧ Monotone (iid r y n c) := by
  induction n generalizing c with
  | zero => rw [iid_zero]; exact ⟨hc, hm⟩
  | succ n ih => rw [iid_succ]; exact ih (smooth_convex hr hc) (smooth_mono hr hm)

theorem CondIcxLE.congr_info {p : Ω → ℝ} {Z : Ω → κ} {Z' : Ω → κ'} {X : Ω → ℝ}
    {r y : Λ → ℝ} (same : ∀ a b, Z' a = Z' b ↔ Z a = Z b) (h : CondIcxLE p Z X r y) :
    CondIcxLE p Z' X r y := by
  intro g hg hm ω₀
  have e : (univ.filter fun ω ↦ Z' ω = Z' ω₀) = univ.filter fun ω ↦ Z ω = Z ω₀ :=
    filter_congr fun ω _ ↦ same ω ω₀
  rw [e]
  exact h g hg hm ω₀

theorem condStep {p : Ω → ℝ} {Z : Ω → κ} {X : Ω → ℝ} {r y : Λ → ℝ}
    (h : CondIcxLE p Z X r y) (S : κ → ℝ) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hm : Monotone g) :
    ∑ ω, p ω * g (S (Z ω) + X ω) ≤ ∑ ω, p ω * smooth r y g (S (Z ω)) := by
  have fibers : ∀ f : Ω → ℝ, ∑ ω, f ω = ∑ z ∈ univ.image Z, ∑ ω with Z ω = z, f ω :=
    fun f ↦ (sum_fiberwise_of_maps_to (fun ω _ ↦ mem_image_of_mem Z (mem_univ ω)) f).symm
  rw [fibers fun ω ↦ p ω * g (S (Z ω) + X ω), fibers fun ω ↦ p ω * smooth r y g (S (Z ω))]
  refine sum_le_sum fun z hz ↦ ?_
  obtain ⟨ω₀, -, rfl⟩ := mem_image.mp hz
  calc ∑ ω with Z ω = Z ω₀, p ω * g (S (Z ω) + X ω)
      = ∑ ω with Z ω = Z ω₀, p ω * g (S (Z ω₀) + X ω) :=
        sum_congr rfl fun ω hω ↦ by rw [(mem_filter.mp hω).2]
    _ ≤ (∑ ω with Z ω = Z ω₀, p ω) * ∑ l, r l * g (S (Z ω₀) + y l) :=
        h _ (shift_convex hg _) (fun _ _ hab ↦ hm (by linarith)) ω₀
    _ = ∑ ω with Z ω = Z ω₀, p ω * smooth r y g (S (Z ω)) := by
        rw [sum_mul]
        exact sum_congr rfl fun ω hω ↦ by rw [(mem_filter.mp hω).2, smooth]

/-- Chain bound started from a base variable `S₀ (Z₀ ω)`: each cell `X t`, given `Z₀` and the
cells before it, is below the reference cell in increasing convex order. -/
theorem chainFrom {p : Ω → ℝ} {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) (Z₀ : Ω → κ) (S₀ : κ → ℝ)
    (X : ℕ → Ω → ℝ) (n : ℕ)
    (h : ∀ t < n, CondIcxLE p (fun ω ↦ (Z₀ ω, fun s : Fin t ↦ X s ω)) (X t) r y)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, p ω * c (S₀ (Z₀ ω) + ∑ t ∈ range n, X t ω) ≤
      ∑ ω, p ω * iid r y n c (S₀ (Z₀ ω)) := by
  induction n generalizing c with
  | zero => simp [iid_zero]
  | succ n ih =>
    have step := condStep (h n (Nat.lt_succ_self n))
      (fun zv : κ × (Fin n → ℝ) ↦ S₀ zv.1 + ∑ i, zv.2 i) hc hm
    have e : ∀ ω, ∑ i : Fin n, X i ω = ∑ t ∈ range n, X t ω :=
      fun ω ↦ (sum_range fun t ↦ X t ω).symm
    simp only [e] at step
    calc ∑ ω, p ω * c (S₀ (Z₀ ω) + ∑ t ∈ range (n + 1), X t ω)
        = ∑ ω, p ω * c (S₀ (Z₀ ω) + ∑ t ∈ range n, X t ω + X n ω) :=
          sum_congr rfl fun ω _ ↦ by rw [sum_range_succ, add_assoc]
      _ ≤ ∑ ω, p ω * smooth r y c (S₀ (Z₀ ω) + ∑ t ∈ range n, X t ω) := step
      _ ≤ ∑ ω, p ω * iid r y n (smooth r y c) (S₀ (Z₀ ω)) :=
          ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)) (smooth_convex hr hc) (smooth_mono hr hm)
      _ = _ := by rw [iid_succ]

/-- **Chain** (`budget.md`, section 2). Cells `X 0, …, X (n-1)` on a finite sample space with
weights `p` of total 1. If each cell, given the values of the cells before it, is below the
reference cell `(r, y)` in increasing convex order, the mean cost of the column is at most
the mean cost of `n` independent reference cells. -/
theorem chain {p : Ω → ℝ} (total : ∑ ω, p ω = 1) {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l)
    (X : ℕ → Ω → ℝ) (n : ℕ)
    (h : ∀ t < n, CondIcxLE p (fun ω ↦ fun s : Fin t ↦ X s ω) (X t) r y)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, p ω * c (∑ t ∈ range n, X t ω) ≤
      ∑ l : Fin n → Λ, (∏ i, r (l i)) * c (∑ i, y (l i)) := by
  have base := chainFrom hr (fun _ : Ω ↦ ()) (fun _ ↦ 0) X n
    (fun t ht ↦ (h t ht).congr_info fun a b ↦ by simp [Prod.ext_iff]) hc hm
  simpa [iid, ← sum_mul, total] using base

/-- A sum of `k` cells, each below `V` in increasing convex order, is below `k * V`, whatever
the joint law of the cells. -/
theorem sum_icx {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {q : Ω' → ℝ}
    (total : ∑ ω, p ω = ∑ ω', q ω') {k : ℕ} {X : Fin k → Ω → ℝ} {V : Ω' → ℝ}
    (hX : ∀ i, IcxLE p (X i) q V) :
    IcxLE p (fun ω ↦ ∑ i, X i ω) q (fun ω' ↦ k * V ω') := by
  intro g hg hm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [← sum_mul, total]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have jensen : ∀ ω, g (∑ i, X i ω) ≤ ∑ i : Fin k, (k : ℝ)⁻¹ * g (k * X i ω) := by
    intro ω
    have h := hg.map_sum_le (t := univ) (w := fun _ : Fin k ↦ (k : ℝ)⁻¹)
      (p := fun i ↦ (k : ℝ) * X i ω) (fun _ _ ↦ by positivity) (by simp [hk'.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simpa [smul_eq_mul, hk'.ne'] using h
  calc ∑ ω, p ω * g (∑ i, X i ω)
      ≤ ∑ ω, p ω * ∑ i : Fin k, (k : ℝ)⁻¹ * g (k * X i ω) :=
        sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (jensen ω) (hp ω)
    _ = ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ ω, p ω * g (k * X i ω) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ ω', q ω' * g (k * V ω') :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hX i _ (scale_convex hg k) fun _ _ hab ↦ hm (mul_le_mul_of_nonneg_left hab hk'.le))
          (by positivity)
    _ = _ := by simp [hk'.ne']

theorem modelB_core {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (total : ∑ ω, p ω = 1)
    {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) (rtotal : ∑ l, r l = 1)
    {k : ℕ} {X : Fin k → Ω → ℝ} (hX : ∀ i, IcxLE p (X i) r y) (m : ℕ)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, p ω * iid r y m c (∑ i, X i ω) ≤
      ∑ a, ∑ l : Fin m → Λ, r a * (∏ j, r (l j)) * c (k * y a + ∑ j, y (l j)) := by
  obtain ⟨gc, gm⟩ := iid_convex_mono (y := y) hr m hc hm
  refine (sum_icx hp (total.trans rtotal.symm) hX _ gc gm).trans (le_of_eq ?_)
  refine sum_congr rfl fun a _ ↦ ?_
  rw [iid, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Model B** (`budget.md`, section 2), sample space written out. The `k` cells `X i` live
on `Ω` with any joint law and marginals below the reference cell. The other `m` cells are
the coordinates of `Fin m → Λ` with the product weights, so they are independent reference
cells also given the `k` cells. -/
theorem modelB_product {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (total : ∑ ω, p ω = 1)
    {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) (rtotal : ∑ l, r l = 1)
    {k : ℕ} {X : Fin k → Ω → ℝ} (hX : ∀ i, IcxLE p (X i) r y) (m : ℕ)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, ∑ l : Fin m → Λ, p ω * (∏ j, r (l j)) * c (∑ i, X i ω + ∑ j, y (l j)) ≤
      ∑ a, ∑ l : Fin m → Λ, r a * (∏ j, r (l j)) * c (k * y a + ∑ j, y (l j)) := by
  refine (le_of_eq ?_).trans (modelB_core hp total hr rtotal hX m hc hm)
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [iid, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Model B** (`budget.md`, section 2) on any finite sample space. The `k` cells `X i` have
marginals below the reference cell and any joint law. Each other cell `Z t`, given the `k`
cells and the cells `Z s` with `s < t`, is below the reference cell; this holds with equality
when the `Z t` are independent reference cells given the `k` cells. -/
theorem modelB {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (total : ∑ ω, p ω = 1)
    {r y : Λ → ℝ} (hr : ∀ l, 0 ≤ r l) (rtotal : ∑ l, r l = 1)
    {k : ℕ} {X : Fin k → Ω → ℝ} (hX : ∀ i, IcxLE p (X i) r y) (Z : ℕ → Ω → ℝ) (m : ℕ)
    (hZ : ∀ t < m,
      CondIcxLE p (fun ω ↦ ((fun i ↦ X i ω), fun s : Fin t ↦ Z s ω)) (Z t) r y)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, p ω * c (∑ i, X i ω + ∑ t ∈ range m, Z t ω) ≤
      ∑ a, ∑ l : Fin m → Λ, r a * (∏ j, r (l j)) * c (k * y a + ∑ j, y (l j)) :=
  (chainFrom hr (fun ω ↦ fun i ↦ X i ω) (fun v ↦ ∑ i, v i) Z m hZ hc hm).trans
    (modelB_core hp total hr rtotal hX m hc hm)

theorem stopLoss_convex (d : ℝ) : ConvexOn ℝ Set.univ fun x : ℝ ↦ max 0 (x - d) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  have hx := mul_le_mul_of_nonneg_left (le_max_right 0 (x - d)) ha
  have hz := mul_le_mul_of_nonneg_left (le_max_right 0 (z - d)) hb
  have e : a * x + b * z - d = a * (x - d) + b * (z - d) := by linear_combination d * hab
  linarith

theorem stopLoss_mono (d : ℝ) : Monotone fun x : ℝ ↦ max 0 (x - d) :=
  fun _ _ h ↦ max_le_max le_rfl (by linarith)

/-- On a finite set of points a convex nondecreasing function is a constant plus a nonnegative
combination of the stop-loss functions `x ↦ max 0 (x - d)`. -/
theorem stopLoss_decomposition {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hm : Monotone g)
    (P : Finset ℝ) :
    ∃ (c₀ : ℝ) (w : ℝ → ℝ), (∀ d, 0 ≤ w d) ∧
      (∀ x ∈ P, g x = c₀ + ∑ d ∈ P, w d * max 0 (x - d)) ∧
      (P.Nonempty → ∀ x, (∀ d ∈ P, d ≤ x) → c₀ + ∑ d ∈ P, w d * max 0 (x - d) ≤ g x) := by
  induction P using Finset.induction_on_max with
  | empty => exact ⟨0, 0, fun _ ↦ le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c₀, w, hw, heq, hle⟩ := ih
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨g a, 0, fun _ ↦ le_rfl, ?_, ?_⟩
      · intro x hx
        simp only [insert_empty, mem_singleton] at hx
        simp [hx]
      · intro _ x hx
        simpa using hm (hx a (by simp))
    have hms : s.max' hs ∈ s := s.max'_mem hs
    have hmax : ∀ d ∈ s, d ≤ s.max' hs := fun d hd ↦ s.le_max' d hd
    have hma : s.max' hs < a := ha _ hms
    generalize s.max' hs = m at hms hmax hma
    have lin : ∀ z, m ≤ z → ∑ d ∈ s, w d * max 0 (z - d) =
        (∑ d ∈ s, w d) * z - ∑ d ∈ s, w d * d := by
      intro z hz
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun d hd ↦ by
        rw [max_eq_right (by linarith [hmax d hd])]
        ring
    have em : g m = c₀ + ((∑ d ∈ s, w d) * m - ∑ d ∈ s, w d * d) := by
      rw [heq m hms, lin m le_rfl]
    have below : c₀ + ((∑ d ∈ s, w d) * a - ∑ d ∈ s, w d * d) ≤ g a := by
      rw [← lin a hma.le]
      exact hle hs a fun d hd ↦ (ha d hd).le
    generalize ∑ d ∈ s, w d = W at lin em below
    generalize ∑ d ∈ s, w d * d = D at lin em below
    obtain ⟨δ, hδ0, hδa⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ * (a - m) = g a - (c₀ + (W * a - D)) :=
      ⟨(g a - (c₀ + (W * a - D))) / (a - m), div_nonneg (by linarith) (by linarith),
        div_mul_cancel₀ _ (by linarith : a - m ≠ 0)⟩
    have key : ∀ x, ∑ d ∈ insert a s,
        (if d = a then 0 else w d + if d = m then δ else 0) * max 0 (x - d) =
        ∑ d ∈ s, w d * max 0 (x - d) + δ * max 0 (x - m) := by
      intro x
      rw [sum_insert has]
      simp only [↓reduceIte, zero_mul, zero_add]
      have term : ∀ d ∈ s, (if d = a then 0 else w d + if d = m then δ else 0) * max 0 (x - d) =
          w d * max 0 (x - d) + if d = m then δ * max 0 (x - d) else 0 := by
        intro d hd
        have hda : d ≠ a := fun h ↦ has (h ▸ hd)
        simp only [hda, ↓reduceIte]
        split_ifs <;> ring
      rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq']
      simp only [hms, ↓reduceIte]
    refine ⟨c₀, fun d ↦ if d = a then 0 else w d + if d = m then δ else 0, ?_, ?_, ?_⟩
    · intro d
      have := hw d
      beta_reduce
      split_ifs <;> linarith
    · intro x hx
      rw [key]
      rcases mem_insert.mp hx with rfl | hxs
      · rw [lin x hma.le, max_eq_right (by linarith)]
        linarith
      · rw [max_eq_left (by linarith [hmax x hxs]), mul_zero, add_zero]
        exact heq x hxs
    · intro _ x hx
      have hax : a ≤ x := hx a (mem_insert_self a s)
      rw [key, lin x (by linarith), max_eq_right (by linarith)]
      rcases hax.eq_or_lt with rfl | hlt
      · linarith
      have slope := hg.slope_mono_adjacent (Set.mem_univ m) (Set.mem_univ x) hma hlt
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at slope
      have rise : g a - g m = (W + δ) * (a - m) := by linarith
      rw [rise] at slope
      have run : (W + δ) * (x - a) ≤ g x - g a :=
        le_of_mul_le_mul_right (by linarith) (by linarith : 0 < a - m)
      linarith

theorem stopLoss_expand {P : Finset ℝ} {g w : ℝ → ℝ} {c₀ : ℝ}
    (heq : ∀ x ∈ P, g x = c₀ + ∑ d ∈ P, w d * max 0 (x - d)) (p X : Ω → ℝ)
    (hX : ∀ ω, X ω ∈ P) :
    ∑ ω, p ω * g (X ω) = c₀ * ∑ ω, p ω + ∑ d ∈ P, w d * ∑ ω, p ω * max 0 (X ω - d) := by
  calc ∑ ω, p ω * g (X ω)
      = ∑ ω, (c₀ * p ω + ∑ d ∈ P, w d * (p ω * max 0 (X ω - d))) :=
        sum_congr rfl fun ω _ ↦ by
          rw [heq _ (hX ω), mul_add, mul_sum, mul_comm]
          congr 1
          exact sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_comm]
        simp only [mul_sum]

/-- Smaller mean stop-loss at every level is the increasing convex order, for two finite laws
of equal total weight. -/
theorem icx_of_stopLoss {p X : Ω → ℝ} {q V : Ω' → ℝ} (total : ∑ ω, p ω = ∑ ω', q ω')
    (h : ∀ d, ∑ ω, p ω * max 0 (X ω - d) ≤ ∑ ω', q ω' * max 0 (V ω' - d)) :
    IcxLE p X q V := by
  intro g hg hm
  obtain ⟨c₀, w, hw, heq, -⟩ := stopLoss_decomposition hg hm (univ.image X ∪ univ.image V)
  rw [stopLoss_expand heq p X fun ω ↦ mem_union_left _ (mem_image_of_mem X (mem_univ ω)),
    stopLoss_expand heq q V fun ω ↦ mem_union_right _ (mem_image_of_mem V (mem_univ ω)), total]
  exact add_le_add le_rfl (sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (h d) (hw d))

omit [Fintype Ω'] in
theorem comonotone_order {V T : Ω' → ℝ} (h : ∀ a b, 0 ≤ (V a - V b) * (T a - T b))
    {a b : Ω'} (hab : V a + T a ≤ V b + T b) : V a ≤ V b ∧ T a ≤ T b := by
  have hab' := h a b
  constructor <;> by_contra hc <;> rw [not_le] at hc
  · have h2 : T a - T b ≤ V b - V a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hc).le,
      mul_pos (sub_pos.mpr hc) (sub_pos.mpr hc)]
  · have h2 : V a - V b ≤ T b - T a := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hc).le,
      mul_pos (sub_pos.mpr hc) (sub_pos.mpr hc)]

theorem stopLoss_split {v t d d₁ d₂ : ℝ} (hd : d₁ + d₂ = d)
    (lo : v + t ≤ d → v ≤ d₁ ∧ t ≤ d₂) (hi : d < v + t → d₁ ≤ v ∧ d₂ ≤ t) :
    max 0 (v + t - d) = max 0 (v - d₁) + max 0 (t - d₂) := by
  rcases le_or_gt (v + t) d with h | h
  · obtain ⟨a, b⟩ := lo h
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · obtain ⟨a, b⟩ := hi h
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith

/-- For a comonotone pair every stop-loss level splits into two levels at which the stop-loss
of the sum is the sum of the stop-losses. -/
theorem comonotone_split {V T : Ω' → ℝ} (h : ∀ a b, 0 ≤ (V a - V b) * (T a - T b)) (d : ℝ) :
    ∃ d₁ d₂, d₁ + d₂ = d ∧
      ∀ ω, max 0 (V ω + T ω - d) = max 0 (V ω - d₁) + max 0 (T ω - d₂) := by
  rcases (univ.filter fun ω ↦ d < V ω + T ω).eq_empty_or_nonempty with hH | hH
  · have low : ∀ ω, V ω + T ω ≤ d := fun ω ↦ not_lt.mp fun hω ↦ by
      have : ω ∈ univ.filter fun ω ↦ d < V ω + T ω := by simp [hω]
      simp [hH] at this
    rcases isEmpty_or_nonempty Ω' with he | hne
    · exact ⟨d, 0, add_zero d, fun ω ↦ (he.false ω).elim⟩
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun ω ↦ V ω + T ω) univ_nonempty
    refine ⟨d - T m, T m, by ring, fun ω ↦ stopLoss_split (by ring) (fun _ ↦ ?_)
      fun hω ↦ absurd hω (not_lt.mpr (low ω))⟩
    obtain ⟨a, b⟩ := comonotone_order h (hm ω (mem_univ ω))
    exact ⟨by linarith [low m], b⟩
  obtain ⟨u, huH, hu⟩ := exists_min_image _ (fun ω ↦ V ω + T ω) hH
  have hud : d < V u + T u := (mem_filter.mp huH).2
  have high : ∀ ω, d < V ω + T ω → V u ≤ V ω ∧ T u ≤ T ω := fun ω hω ↦
    comonotone_order h (hu ω (by simp [hω]))
  have under : ∀ ω, V ω + T ω ≤ d → V ω ≤ V u ∧ T ω ≤ T u := fun ω hω ↦
    comonotone_order h (by linarith)
  rcases (univ.filter fun ω ↦ V ω + T ω ≤ d).eq_empty_or_nonempty with hL | hL
  · refine ⟨d - T u, T u, by ring, fun ω ↦ stopLoss_split (by ring) (fun hω ↦ ?_) fun hω ↦ ?_⟩
    · have : ω ∈ univ.filter fun ω ↦ V ω + T ω ≤ d := by simp [hω]
      simp [hL] at this
    · obtain ⟨a, b⟩ := high ω hω
      exact ⟨by linarith, b⟩
  obtain ⟨m, hmL, hm⟩ := exists_max_image _ (fun ω ↦ V ω + T ω) hL
  have hmd : V m + T m ≤ d := (mem_filter.mp hmL).2
  obtain ⟨mv, mt⟩ := under m hmd
  refine ⟨max (V m) (d - T u), d - max (V m) (d - T u), by ring,
    fun ω ↦ stopLoss_split (by ring) (fun hω ↦ ?_) fun hω ↦ ?_⟩
  · obtain ⟨a, b⟩ := comonotone_order h (hm ω (by simp [hω]))
    have : max (V m) (d - T u) ≤ d - T ω := max_le (by linarith) (by linarith)
    exact ⟨a.trans (le_max_left _ _), by linarith⟩
  · obtain ⟨a, b⟩ := high ω hω
    exact ⟨max_le (by linarith) (by linarith), by linarith [le_max_right (V m) (d - T u)]⟩

/-- The comonotone sum is the largest sum in increasing convex order: if `A` is below `V` and
`W` is below `T`, and `V`, `T` are comonotone, then `A + W` is below `V + T`, whatever the
joint law of `A` and `W`. -/
theorem comonotone_icx {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {q : Ω' → ℝ}
    (total : ∑ ω, p ω = ∑ ω', q ω') {A W : Ω → ℝ} {V T : Ω' → ℝ}
    (comonotone : ∀ a b, 0 ≤ (V a - V b) * (T a - T b))
    (hA : IcxLE p A q V) (hW : IcxLE p W q T) :
    IcxLE p (fun ω ↦ A ω + W ω) q (fun ω' ↦ V ω' + T ω') := by
  refine icx_of_stopLoss total fun d ↦ ?_
  obtain ⟨d₁, d₂, hd, split⟩ := comonotone_split comonotone d
  calc ∑ ω, p ω * max 0 (A ω + W ω - d)
      ≤ ∑ ω, (p ω * max 0 (A ω - d₁) + p ω * max 0 (W ω - d₂)) :=
        sum_le_sum fun ω _ ↦ by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (hp ω)
          · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
          · linarith [le_max_right 0 (A ω - d₁), le_max_right 0 (W ω - d₂)]
    _ ≤ ∑ ω', q ω' * max 0 (V ω' - d₁) + ∑ ω', q ω' * max 0 (T ω' - d₂) := by
        rw [sum_add_distrib]
        exact add_le_add (hA _ (stopLoss_convex d₁) (stopLoss_mono d₁))
          (hW _ (stopLoss_convex d₂) (stopLoss_mono d₂))
    _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun ω' _ ↦ by rw [split ω', mul_add]

/-- **Model A** (`budget.md`, section 2). The `k` cells `X i` and the sum `W` of the other
cells live on `Ω` with any joint law. `(q, V, T)` is a comonotone coupling: `V` plays the
reference cell and `T` the sum of the other cells. If every `X i` is below `V` and `W` is
below `T` in increasing convex order, the mean cost is at most that of `k * V + T`. -/
theorem modelA {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {q : Ω' → ℝ}
    (total : ∑ ω, p ω = ∑ ω', q ω') {k : ℕ} {X : Fin k → Ω → ℝ} {W : Ω → ℝ}
    {V T : Ω' → ℝ} (comonotone : ∀ a b, 0 ≤ (V a - V b) * (T a - T b))
    (hX : ∀ i, IcxLE p (X i) q V) (hW : IcxLE p W q T)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, p ω * c (∑ i, X i ω + W ω) ≤ ∑ ω', q ω' * c (k * V ω' + T ω') :=
  comonotone_icx hp total
    (fun a b ↦ by
      have e : (k * V a - k * V b) * (T a - T b) = k * ((V a - V b) * (T a - T b)) := by ring
      rw [e]
      exact mul_nonneg (Nat.cast_nonneg k) (comonotone a b))
    (sum_icx hp total hX) hW c hc hm

/-- Two comonotone couplings whose marginals are below each other in both directions, as they
are when the marginal laws are equal, give the same mean cost. So the bound of `modelA` does
not depend on which comonotone coupling is used. -/
theorem comonotone_value {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {q : Ω' → ℝ} (hq : ∀ ω', 0 ≤ q ω')
    (total : ∑ ω, p ω = ∑ ω', q ω') {A W : Ω → ℝ} {V T : Ω' → ℝ}
    (left : ∀ a b, 0 ≤ (A a - A b) * (W a - W b))
    (right : ∀ a b, 0 ≤ (V a - V b) * (T a - T b))
    (hAV : IcxLE p A q V) (hVA : IcxLE q V p A) (hWT : IcxLE p W q T) (hTW : IcxLE q T p W)
    {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) (hm : Monotone c) :
    ∑ ω, p ω * c (A ω + W ω) = ∑ ω', q ω' * c (V ω' + T ω') :=
  le_antisymm (comonotone_icx hp total right hAV hWT c hc hm)
    (comonotone_icx hq total.symm left hVA hTW c hc hm)

end AkitaBudget
