namespace AkitaOffset

namespace Enc

/-! ## Signed masks and the shell -/

variable {d : ℕ}

/-- The pairing of a mask with a coefficient vector. -/
def dot (c x : Fin d → ℤ) : ℤ := ∑ i, c i * x i

/-- A signed `w`-subset of the `d` positions. Same text as `AkitaFilter.IsShell`. -/
def IsShell (w : ℕ) (c : Fin d → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #{i | c i ≠ 0} = w

instance (w : ℕ) : DecidablePred (IsShell (d := d) w) := fun c => by
  unfold IsShell
  infer_instance

/-- The full shell of signed `w`-subsets. Same text as `AkitaFilter.shell`. -/
def shell (d w : ℕ) : Finset (Fin d → ℤ) :=
  {c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ) | IsShell w c}

theorem mem_shell {w : ℕ} {c : Fin d → ℤ} : c ∈ shell d w ↔ IsShell w c := by
  unfold shell
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  simpa using h.1 i

theorem IsShell.signed {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) (σ : Equiv.Perm (Fin d))
    (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1) : IsShell w (fun q => s q * c (σ q)) := by
  refine ⟨fun q => ?_, ?_⟩
  · rcases hs q with h | h <;> rcases hc.1 (σ q) with h' | h' | h' <;> simp [h, h']
  · rw [← hc.2]
    refine card_equiv σ fun q => ?_
    simp only [mem_filter, mem_univ, true_and]
    rcases hs q with h | h <;> simp [h]

/-- A signed permutation of the coefficients. -/
def sperm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1) :
    (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun c := fun q => s (π.symm q) * c (π.symm q)
  invFun c := fun p => s p * c (π p)
  left_inv c := by
    funext p
    rcases hs p with h | h <;> simp [h]
  right_inv c := by
    funext q
    rcases hs (π.symm q) with h | h <;> simp [h]

theorem dot_sperm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1)
    (c x : Fin d → ℤ) : dot (sperm π s hs c) x = dot c (fun p => s p * x (π p)) := by
  unfold dot
  rw [← Equiv.sum_comp π]
  refine sum_congr rfl fun p _ => ?_
  simp only [sperm, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  ring

theorem isShell_sperm {w : ℕ} (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ)
    (hs : ∀ p, s p = 1 ∨ s p = -1) (c : Fin d → ℤ) :
    IsShell w (sperm π s hs c) ↔ IsShell w c := by
  constructor
  · intro h
    have h' := h.signed π s hs
    have e : (fun q => s q * sperm π s hs c (π q)) = c := (sperm π s hs).left_inv c
    rw [e] at h'
    exact h'
  · intro h
    exact h.signed π.symm (fun q => s (π.symm q)) fun q => hs _

/-- If `|y|` is a rearrangement of `|x|`, pairing with `y` over the shell is pairing with `x`. -/
theorem exists_sperm (w : ℕ) (x y : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (h : ∀ p, |y p| = |x (π p)|) :
    ∃ τ : (Fin d → ℤ) ≃ (Fin d → ℤ), (∀ c, τ c ∈ shell d w ↔ c ∈ shell d w) ∧
      ∀ c, dot (τ c) x = dot c y := by
  let s : Fin d → ℤ := fun p => if y p = x (π p) then 1 else -1
  have hs : ∀ p, s p = 1 ∨ s p = -1 := fun p => by
    by_cases hp : y p = x (π p) <;> simp [s, hp]
  refine ⟨sperm π s hs, fun c => by rw [mem_shell, mem_shell, isShell_sperm], fun c => ?_⟩
  rw [dot_sperm]
  unfold dot
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : y p = x (π p)
  · have hsp : s p = 1 := by simp [s, hp]
    show c p * (s p * x (π p)) = c p * y p
    rw [hsp, hp]
    ring
  · have hsp : s p = -1 := by simp [s, hp]
    show c p * (s p * x (π p)) = c p * y p
    rw [hsp, (abs_eq_abs.1 (h p)).resolve_left hp]
    ring

theorem sum_rows_congr {R : ℕ} (w : ℕ) (x y : Fin R → Fin d → ℤ)
    (π : Fin R → Equiv.Perm (Fin d)) (h : ∀ r p, |y r p| = |x r (π r p)|)
    (Φ : (Fin R → ℤ) → ℝ) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d w, Φ (fun r => dot (M r) (y r)) =
      ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d w, Φ (fun r => dot (M r) (x r)) := by
  choose τ hτ1 hτ2 using fun r => exists_sperm w (x r) (y r) (π r) (h r)
  refine sum_equiv (Equiv.piCongrRight τ) (fun M => ?_) fun M _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.piCongrRight_apply, Pi.map_apply]
    exact forall_congr' fun r => (hτ1 r (M r)).symm
  · congr 1
    funext r
    exact (hτ2 r (M r)).symm

/-- A sum of products over the shell, split by support. -/
theorem sum_shell_prod (w : ℕ) (f : Fin d → ℤ → ℝ) :
    ∑ c ∈ shell d w, ∏ p, f p (c p) =
      ∑ S ∈ powersetCard w (univ : Finset (Fin d)),
        ∏ p, if p ∈ S then f p 1 + f p (-1) else f p 0 := by
  have hmaps : ∀ c ∈ shell d w,
      (univ.filter fun i => c i ≠ 0) ∈ powersetCard w (univ : Finset (Fin d)) := fun c hc => by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, (mem_shell.1 hc).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun S hS => ?_
  have hfib : ((shell d w).filter fun c => (univ.filter fun i => c i ≠ 0) = S) =
      Fintype.piFinset fun p => if p ∈ S then ({1, -1} : Finset ℤ) else {0} := by
    ext c
    rw [mem_filter, mem_shell, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hc, rfl⟩ p
      by_cases hp : c p = 0
      · simp [hp]
      · have h1 : p ∈ univ.filter fun i => c i ≠ 0 := by simp [hp]
        simp only [h1, ↓reduceIte, mem_insert, mem_singleton]
        exact (hc.1 p).resolve_left hp
    · intro h
      have hval : ∀ p, (p ∈ S → c p = 1 ∨ c p = -1) ∧ (p ∉ S → c p = 0) := fun p => by
        have := h p
        by_cases hp : p ∈ S
        · simp only [hp, ↓reduceIte, mem_insert, mem_singleton] at this
          exact ⟨fun _ => this, fun h' => absurd hp h'⟩
        · simp only [hp, ↓reduceIte, mem_singleton] at this
          exact ⟨fun h' => absurd h' hp, fun _ => this⟩
      have hS' : (univ.filter fun i => c i ≠ 0) = S := by
        ext p
        rw [mem_filter]
        by_cases hp : p ∈ S
        · rcases (hval p).1 hp with h1 | h1 <;> simp [hp, h1]
        · simp [hp, (hval p).2 hp]
      refine ⟨⟨fun p => ?_, by rw [hS']; exact (mem_powersetCard.1 hS).2⟩, hS'⟩
      by_cases hp : p ∈ S
      · exact Or.inr ((hval p).1 hp)
      · exact Or.inl ((hval p).2 hp)
  rw [hfib, ← prod_univ_sum]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [hp]

/-! ## The hinge of the last row -/

/-- The majorant of `E (d + X)_+` for a symmetric `X` with `|X| ≤ 62` and `E X² ≤ 217/4`
(`orbit.md`: `d_+ + 4` at zero, `d_+ + 224λ/(8|d|)` for `0 < |d| < 62`, `d_+` beyond). -/
noncomputable def hinge (d : ℤ) : ℝ :=
  max (d : ℝ) 0 + (if d = 0 then 4 else if |d| < 62 then 217 / (32 * |(d : ℝ)|) else 0)

theorem max_add_max (d x : ℝ) :
    max (d + x) 0 + max (d - x) 0 = 2 * max d 0 + max (|x| - |d|) 0 := by
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases d with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases max_cases (d + x) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases max_cases (d - x) 0 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
    rcases max_cases d 0 with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;>
    rcases max_cases (|x| - |d|) 0 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> linarith

theorem hinge_majorant (d : ℤ) : ∃ a b : ℝ, 0 ≤ a ∧
    (∀ X : ℝ, |X| ≤ 62 → max (|X| - |(d : ℝ)|) 0 ≤ a * X ^ 2 + b) ∧
    a * (217 / 4) + b ≤ 2 * (hinge d - max (d : ℝ) 0) := by
  unfold hinge
  by_cases h0 : d = 0
  · refine ⟨1 / 16, 4, by norm_num, fun X _ => ?_, by simp [h0]; norm_num⟩
    subst h0
    have := sq_abs X
    have := abs_nonneg X
    refine max_le ?_ (by positivity)
    simp only [Int.cast_zero, abs_zero, sub_zero]
    nlinarith [sq_nonneg (|X| - 8)]
  · by_cases h1 : |d| < 62
    · have hD : (0 : ℝ) < |(d : ℝ)| := abs_pos.2 (by exact_mod_cast h0)
      refine ⟨1 / (4 * |(d : ℝ)|), 0, by positivity, fun X _ => ?_, ?_⟩
      · have := sq_abs X
        refine max_le ?_ (by positivity)
        rw [add_zero, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|X| - 2 * |(d : ℝ)|)]
      · simp only [h0, h1, ↓reduceIte, add_sub_cancel_left, add_zero]
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        field_simp
        norm_num
    · refine ⟨0, 0, le_rfl, fun X hX => ?_, by simp [h0, h1]⟩
      have hd : (62 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast not_lt.1 h1
      simp only [zero_mul, add_zero]
      exact max_le (by linarith) le_rfl

/-- The last row, averaged over a symmetric family with the second moment of `I`. -/
theorem hinge_sum {n : ℕ} (I : Finset (Fin n → ℤ)) (hneg : ∀ c ∈ I, -c ∈ I) (x : Fin n → ℤ)
    (hX : ∀ c ∈ I, |dot c x| ≤ 62)
    (h2 : ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 ≤ #I * (217 / 4)) (d : ℤ) :
    ∑ c ∈ I, max (((d + dot c x : ℤ) : ℤ) : ℝ) 0 ≤ #I * hinge d := by
  have hdn : ∀ c : Fin n → ℤ, dot (-c) x = -dot c x := fun c => by simp [dot]
  have hsym : ∑ c ∈ I, max ((d : ℝ) - (dot c x : ℤ)) 0 = ∑ c ∈ I, max ((d : ℝ) + (dot c x : ℤ)) 0 := by
    refine sum_nbij' (fun c => -c) (fun c => -c) hneg hneg (by simp) (by simp) fun c _ => ?_
    rw [hdn]
    push_cast
    ring_nf
  obtain ⟨a, b, ha, hpt, hab⟩ := hinge_majorant d
  have h3 : ∑ c ∈ I, (max ((d : ℝ) + (dot c x : ℤ)) 0 + max ((d : ℝ) - (dot c x : ℤ)) 0) ≤
      ∑ c ∈ I, (2 * max (d : ℝ) 0 + (a * ((dot c x : ℤ) : ℝ) ^ 2 + b)) := by
    refine sum_le_sum fun c hc => ?_
    rw [max_add_max]
    have : |((dot c x : ℤ) : ℝ)| ≤ 62 := by exact_mod_cast hX c hc
    linarith [hpt _ this]
  have h7 : ∑ c ∈ I, (2 * max (d : ℝ) 0 + (a * ((dot c x : ℤ) : ℝ) ^ 2 + b)) =
      #I * (2 * max (d : ℝ) 0) + a * ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 + #I * b := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_sum]
    ring
  rw [sum_add_distrib, hsym, h7] at h3
  have h4 : a * ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 ≤ a * (#I * (217 / 4)) :=
    mul_le_mul_of_nonneg_left h2 ha
  have h5 : (#I : ℝ) * (a * (217 / 4) + b) ≤ #I * (2 * (hinge d - max (d : ℝ) 0)) :=
    mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
  have h6 : ∑ c ∈ I, max (((d + dot c x : ℤ) : ℤ) : ℝ) 0 =
      ∑ c ∈ I, max ((d : ℝ) + (dot c x : ℤ)) 0 :=
    sum_congr rfl fun c _ => by push_cast; rfl
  rw [h6]
  linarith

/-! ## A convex function on a box is at most its largest vertex value -/

theorem box_le_of_vertices {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {a V : ℝ} (ha : 0 < a)
    (hV : ∀ v : ι → ℝ, (∀ i, v i = a ∨ v i = -a) → g v ≤ V) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ a) :
    g x ≤ V := by
  have key : ∀ S : Finset ι, ∀ x : ι → ℝ, (∀ i, |x i| ≤ a) →
      (∀ i, i ∉ S → x i = a ∨ x i = -a) → g x ≤ V := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun x _ h => hV x fun i => h i (notMem_empty i)
    | insert j S hj ih =>
      intro x hx h
      have hxj := abs_le.1 (hx j)
      have ht0 : 0 ≤ (x j + a) / (2 * a) := div_nonneg (by linarith) (by linarith)
      have ht1 : (x j + a) / (2 * a) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hsplit : ((x j + a) / (2 * a)) • Function.update x j a +
          (1 - (x j + a) / (2 * a)) • Function.update x j (-a) = x := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
          field_simp
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          ring
      have hup : ∀ b : ℝ, (b = a ∨ b = -a) → g (Function.update x j b) ≤ V := by
        intro b hb
        refine ih _ (fun i => ?_) fun i hi => ?_
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            rcases hb with rfl | rfl
            · rw [abs_of_pos ha]
            · rw [abs_neg, abs_of_pos ha]
          · rw [Function.update_of_ne hij]
            exact hx i
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact hb
          · rw [Function.update_of_ne hij]
            exact h i fun hmem => (mem_insert.1 hmem).elim hij hi
      have hc := hg.2 (Set.mem_univ (Function.update x j a))
        (Set.mem_univ (Function.update x j (-a))) ht0 (sub_nonneg.2 ht1) (by ring)
      rw [hsplit] at hc
      have h1 := hup a (Or.inl rfl)
      have h2 := hup (-a) (Or.inr rfl)
      simp only [smul_eq_mul] at hc
      nlinarith
  exact key univ x hx fun i hi => absurd (mem_univ i) hi

end Enc

end AkitaOffset
