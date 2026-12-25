/-! ## Steps 2, 3 and 6 of Lemma 5.4 over an abstract law of `z_3` -/

namespace Chain

namespace FinProb

theorem Pr_prod_fst {α β : Type*} [Fintype α] [Fintype β] (P : FinProb α) (Q : α → FinProb β)
    (A : α → Prop) : (P.prod Q).Pr (fun p => A p.1) = P.Pr A := by
  rw [Pr_prod]
  unfold Pr
  exact congrArg P.E (funext fun a => E_const (Q a) (if A a then 1 else 0))

section PiSum

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

theorem E_pi_sum (Q : ι → FinProb D) (f : ι → D → ℝ) :
    (pi Q).E (fun x => ∑ i, f i (x i)) = ∑ i, (Q i).E (f i) := by
  rw [E_sum]
  exact sum_congr rfl fun i _ => E_pi_eval Q i (f i)

/-- The variance of a sum of functions of distinct coordinates. -/
theorem E_pi_sum_centered_sq (Q : ι → FinProb D) (f : ι → D → ℝ) :
    (pi Q).E (fun x => (∑ i, f i (x i) - ∑ i, (Q i).E (f i)) ^ 2) = ∑ i, (Q i).Var (f i) := by
  have h : (fun x : ι → D => (∑ i, f i (x i) - ∑ i, (Q i).E (f i)) ^ 2)
      = fun x => (∑ i, (f i (x i) - (Q i).E (f i))) ^ 2 := by
    funext x
    rw [sum_sub_distrib]
  have hc : ∀ l, (Q l).E (fun d => f l d - (Q l).E (f l)) = 0 := fun l => by
    rw [E_sub, E_const, sub_self]
  rw [h, E_sq_sum]
  refine sum_congr rfl fun i _ => ?_
  refine (sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (mem_univ i) h)).trans ?_
  · exact (E_pi_two Q (Ne.symm hl) (fun d => f i d - (Q i).E (f i))
      (fun d => f l d - (Q l).E (f l))).trans (by rw [hc, zero_mul])
  · refine (E_pi_eval Q i (fun d => (f i d - (Q i).E (f i)) * (f i d - (Q i).E (f i)))).trans ?_
    unfold Var
    congr 1
    funext d
    ring

end PiSum

end FinProb

end Chain

namespace AkitaOffset

namespace L4

open Chain Chain.FinProb

section Entry

variable {H : Type*} [Fintype H] {I Fd DF : Type} [Fintype I] [DecidableEq I] [Fintype Fd]
  [DecidableEq Fd] [Fintype DF]

omit [DecidableEq I] in
/-- Step 3: `Var(H | z) ≤ 2 (‖z‖²_w/1024 + (W ‖z‖²_w)^{1/2}/32 + W/4)` for weights in `[0, 2]`. -/
theorem top_var_le (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw2 : ∀ i, w i ≤ 2) (z : I → ℤ) :
    ∑ i, (uniform (Fin 32)).Var (fun d => w i * topSq (z i) d)
      ≤ 2 * ((∑ i, w i * (z i : ℝ) ^ 2) / 1024
          + Real.sqrt ((∑ i, w i) * ∑ i, w i * (z i : ℝ) ^ 2) / 32 + (∑ i, w i) / 4) := by
  have h1 : ∀ i, (uniform (Fin 32)).Var (fun d => w i * topSq (z i) d)
      ≤ 2 * (w i * (z i : ℝ) ^ 2 / 1024 + w i * |(z i : ℝ)| / 32 + w i / 4) := by
    intro i
    rw [Var_const_mul]
    have hv := topSq_var_le (z i)
    have hsq : (|(z i : ℝ)| / 32 + 1 / 2) ^ 2
        = (z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4 := by
      rw [add_sq, div_pow, sq_abs]
      ring
    rw [hsq] at hv
    have hb0 : 0 ≤ (z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4 := by positivity
    have hw : w i ^ 2 ≤ 2 * w i := by nlinarith [hw0 i, hw2 i]
    calc w i ^ 2 * (uniform (Fin 32)).Var (topSq (z i))
        ≤ w i ^ 2 * ((z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4) :=
          mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ ≤ 2 * w i * ((z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4) :=
          mul_le_mul_of_nonneg_right hw hb0
      _ = _ := by ring
  have hcs : ∑ i, w i * |(z i : ℝ)|
      ≤ Real.sqrt ((∑ i, w i) * ∑ i, w i * (z i : ℝ) ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * |(z i : ℝ)|)
    have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * |(z i : ℝ)|) = w i * |(z i : ℝ)| := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 i)]
    have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw0 i)
    have e3 : ∀ i, (Real.sqrt (w i) * |(z i : ℝ)|) ^ 2 = w i * (z i : ℝ) ^ 2 := by
      intro i
      rw [mul_pow, Real.sq_sqrt (hw0 i), sq_abs]
    simp only [e1, e2, e3] at h
    rwa [← Real.sqrt_mul (sum_nonneg fun i _ => hw0 i)] at h
  calc ∑ i, (uniform (Fin 32)).Var (fun d => w i * topSq (z i) d)
      ≤ ∑ i, 2 * (w i * (z i : ℝ) ^ 2 / 1024 + w i * |(z i : ℝ)| / 32 + w i / 4) :=
        sum_le_sum fun i _ => h1 i
    _ = 2 * ((∑ i, w i * (z i : ℝ) ^ 2) / 1024 + (∑ i, w i * |(z i : ℝ)|) / 32
          + (∑ i, w i) / 4) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_div, sum_div, sum_div]
    _ ≤ _ := by linarith

/-- **Lemma 5.4, Steps 2, 3 and 6**, for any law `μ` of the history that fixes `z_3 = z h`, a
fresh uniform `u^(3)` and fresh field units `XF`. `‖z_3‖²_w = Dc + X + Qr` with `E X = 0`,
`E X² ≤ VX`, `Qr ≥ 0` and `E Qr ≤ EQ` are the outputs of Step 5; `binB` bounds the binary cells. -/
theorem entry_abstract (μ : FinProb H) (z : H → I → ℤ) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw2 : ∀ i, w i ≤ 2) (QF : FinProb DF) (XF : Fd → DF → ℝ) {W1 W2 μF V M : ℝ}
    (hW1 : ∑ i, w i = W1) (hW2 : ∑ i, w i ^ 2 = W2) (hFmean : ∑ f, QF.E (XF f) ≤ μF)
    (hFM : ∀ f d, XF f d - QF.E (XF f) ≤ M) (hM : 341 ≤ M)
    (hV : 23529 / 4 * W2 + ∑ f, QF.Var (XF f) ≤ V) (hV0 : 0 < V)
    (X Qr : H → ℝ) {Dc VX EQ : ℝ} (hN : ∀ h, ∑ i, w i * (z h i : ℝ) ^ 2 = Dc + X h + Qr h)
    (hQ0 : ∀ h, 0 ≤ Qr h) (hX0 : μ.E X = 0) (hX2 : μ.E (fun h => X h ^ 2) ≤ VX)
    (hQ : μ.E Qr ≤ EQ) {δF δt sX sQ binB e4 : ℝ} (hδF : 0 ≤ δF) (hδt : 0 < δt) (hsX : 0 < sX)
    (hsQ : 0 < sQ)
    (he4 : 171 / 2 * W1 + μF + binB + W1 / 4 + Dc / 1024 + δF + δt + sX + sQ ≤ e4) :
    ((μ.prod fun _ => pi fun _ : I => uniform (Fin 32)).prod fun _ => pi fun _ : Fd => QF).Pr
        (fun ω => e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + binB)
      ≤ Real.exp (-(δF ^ 2) / (2 * (V + M * δF / 3)))
        + 2 * ((Dc + EQ) / 1024 + Real.sqrt (W1 * (Dc + EQ)) / 32 + W1 / 4)
          / (2 * ((Dc + EQ) / 1024 + Real.sqrt (W1 * (Dc + EQ)) / 32 + W1 / 4) + δt ^ 2)
        + VX / (VX + (1024 * sX) ^ 2) + EQ / (1024 * sQ) := by
  set U : FinProb (I → Fin 32) := pi fun _ : I => uniform (Fin 32) with hU
  set Φ : FinProb (Fd → DF) := pi fun _ : Fd => QF with hΦ
  set HC : H → ℝ := fun h => ∑ i, (uniform (Fin 32)).E (fun d => w i * topSq (z h i) d) with hHC
  have hW10 : 0 ≤ W1 := hW1 ▸ sum_nonneg fun i _ => hw0 i
  have hHCle : ∀ h, HC h ≤ (Dc + X h + Qr h) / 1024 + W1 / 4 := by
    intro h
    rw [← hN h, ← hW1, sum_div, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [E_const_mul]
    have := mul_le_mul_of_nonneg_left (topSq_mean_le (z h i)) (hw0 i)
    linarith
  have hEN : μ.E (fun h => Dc + X h + Qr h) ≤ Dc + EQ := by
    rw [E_add, E_add, E_const, hX0]
    linarith
  have hcover : ∀ ω : (H × (I → Fin 32)) × (Fd → DF),
      e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + binB →
      ((171 / 2 * W1 + μF + δF ≤ ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f)
        ∨ δt ≤ ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) - HC ω.1.1)
        ∨ 1024 * sX ≤ X ω.1.1) ∨ 1024 * sQ ≤ Qr ω.1.1 := by
    intro ω hω
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
    have := hHCle ω.1.1
    linarith
  refine (Pr_mono _ hcover).trans ?_
  refine (Pr_or_le _ _ _).trans (add_le_add ((Pr_or_le _ _ _).trans (add_le_add
    ((Pr_or_le _ _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [Pr_prod, E_prod]
    refine E_le_of_le _ fun h => ?_
    have hm : ∀ i, (uniform (Fin 32)).E (fun d => w i * lowSq (z h i) d) = w i * (171 / 2) :=
      fun i => by rw [E_const_mul, lowSq_mean]
    refine bernstein_two_blocks (fun _ : I => uniform (Fin 32)) (fun _ : Fd => QF)
      (fun i d => w i * lowSq (z h i) d) XF ?_ ?_ hFM ?_ hV0 (by linarith) hδF
    · simp only [hm]
      rw [← sum_mul, hW1]
      linarith
    · intro i d
      rw [hm]
      have h1 := mul_le_mul_of_nonneg_left (lowSq_le (z h i) d) (hw0 i)
      nlinarith [hw0 i, hw2 i]
    · have hv : ∀ i, (uniform (Fin 32)).Var (fun d => w i * lowSq (z h i) d)
          = w i ^ 2 * (23529 / 4) := fun i => by rw [Var_const_mul, lowSq_var]
      simp only [hv]
      rw [← sum_mul, hW2]
      linarith
  · rw [Pr_prod_fst _ _ (fun p : H × (I → Fin 32) =>
      δt ≤ ∑ i, w i * topSq (z p.1 i) (p.2 i) - HC p.1)]
    refine cantelli _ (fun p : H × (I → Fin 32) => ∑ i, w i * topSq (z p.1 i) (p.2 i) - HC p.1)
      ?_ ?_ hδt
    · rw [E_prod]
      refine (E_le_of_le _ fun h => le_of_eq ?_)
      show U.E (fun u => ∑ i, w i * topSq (z h i) (u i) - HC h) = 0
      rw [E_sub, E_const, hU,
        E_pi_sum (fun _ : I => uniform (Fin 32)) (fun i d => w i * topSq (z h i) d)]
      exact sub_self _
    · rw [E_prod]
      have h1 : ∀ h, U.E (fun u => (∑ i, w i * topSq (z h i) (u i) - HC h) ^ 2)
          ≤ 1 / 512 * (Dc + X h + Qr h)
            + (1 / 16 * Real.sqrt (W1 * (Dc + X h + Qr h)) + W1 / 2) := by
        intro h
        have h2 := E_pi_sum_centered_sq (fun _ : I => uniform (Fin 32))
          (fun i d => w i * topSq (z h i) d)
        have h3 := top_var_le w hw0 hw2 (z h)
        rw [hN h, hW1] at h3
        rw [hU, hHC]
        rw [h2]
        linarith
      refine (μ.E_mono h1).trans ?_
      rw [E_add, E_add, E_const_mul, E_const_mul, E_const]
      have h4 : μ.E (fun h => Real.sqrt (W1 * (Dc + X h + Qr h)))
          ≤ Real.sqrt (W1 * (Dc + EQ)) := by
        refine (E_sqrt_le μ _ fun h => ?_).trans (Real.sqrt_le_sqrt ?_)
        · rw [← hN h]
          exact mul_nonneg hW10 (sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))
        · rw [E_const_mul]
          exact mul_le_mul_of_nonneg_left hEN hW10
      linarith
  · rw [Pr_prod_fst _ _ (fun p : H × (I → Fin 32) => 1024 * sX ≤ X p.1),
      Pr_prod_fst _ _ (fun h : H => 1024 * sX ≤ X h)]
    exact cantelli μ X hX0.le hX2 (by positivity)
  · rw [Pr_prod_fst _ _ (fun p : H × (I → Fin 32) => 1024 * sQ ≤ Qr p.1),
      Pr_prod_fst _ _ (fun h : H => 1024 * sQ ≤ Qr h)]
    exact (markov μ Qr hQ0 (by positivity)).trans
      (div_le_div_of_nonneg_right hQ (by positivity))

end Entry

end L4

end AkitaOffset

