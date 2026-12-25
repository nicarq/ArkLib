/-! ## Lemma 5.4 under the coupled law -/

namespace AkitaOffset

namespace L4

open Chain Chain.FinProb

section Units

variable {Fd DF : Type*} [Fintype Fd] [Fintype DF]

/-- The field units of `Φ_4`: coefficient `f` contributes `wF f · g`, with `g` the sum of the
seven squared base-32 digits. The three numbers are the field digit laws of slice 11
(`budget.field_stats(32, 7)`). -/
theorem field_units (QF : FinProb DF) (g : DF → ℝ) (wF : Fd → ℝ) (hw0 : ∀ f, 0 ≤ wF f)
    (hw2 : ∀ f, wF f ≤ 2) (hW1 : ∑ f, wF f = 108 * 224) (hW2 : ∑ f, wF f ^ 2 = 108 * 416)
    (hmean : QF.E g = 2209760664406 / 4294967197)
    (hvar : QF.Var g ≤ 651091574514910429520658 / 18446743223306036809)
    (hmax : ∀ d, g d ≤ 1540) :
    (∑ f, QF.E (fun d => wF f * g d) ≤ 108 * 224 * (2209760664406 / 4294967197))
      ∧ (∀ f d, wF f * g d - QF.E (fun d => wF f * g d) ≤ 2050.99998066)
      ∧ ∑ f, QF.Var (fun d => wF f * g d)
          ≤ 108 * 416 * (651091574514910429520658 / 18446743223306036809) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [E_const_mul, hmean]
    rw [← sum_mul, hW1]
  · intro f d
    rw [E_const_mul, hmean]
    have h1 := mul_le_mul_of_nonneg_left (hmax d) (hw0 f)
    nlinarith [hw0 f, hw2 f]
  · simp only [Var_const_mul]
    calc ∑ f, wF f ^ 2 * QF.Var g
        ≤ ∑ f, wF f ^ 2 * (651091574514910429520658 / 18446743223306036809) :=
          sum_le_sum fun f _ => mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
      _ = _ := by rw [← sum_mul, hW2]

end Units

section EntryC1

variable {H : Type*} [Fintype H] {I Fd DF : Type} [Fintype I] [DecidableEq I] [Fintype Fd]
  [DecidableEq Fd] [Fintype DF]

/-- `entry_abstract` at the constants of C1: Steps 2, 3 and 6 of Lemma 5.4 with the outputs of
Step 5 as hypotheses on the law `μ` of `z_3`. -/
theorem entry_C1 (μ : FinProb H) (z : H → I → ℤ) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw2 : ∀ i, w i ≤ 2) (hW1 : ∑ i, w i = 114688) (hW2 : ∑ i, w i ^ 2 = 212992)
    (QF : FinProb DF) (XF : Fd → DF → ℝ)
    (hFmean : ∑ f, QF.E (XF f) ≤ 108 * 224 * (2209760664406 / 4294967197))
    (hFM : ∀ f d, XF f d - QF.E (XF f) ≤ 2050.99998066)
    (hFV : ∑ f, QF.Var (XF f) ≤ 108 * 416 * (651091574514910429520658 / 18446743223306036809))
    (X Qr : H → ℝ) (hN : ∀ h, ∑ i, w i * (z h i : ℝ) ^ 2 = 1210582240 + X h + Qr h)
    (hQ0 : ∀ h, 0 ≤ Qr h) (hX0 : μ.E X = 0)
    (hX2 : μ.E (fun h => X h ^ 2) ≤ (7418961.029176903 + 25524876.707169098) ^ 2)
    (hQ : μ.E Qr ≤ 39879985.9776081)
    {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    ((μ.prod fun _ => pi fun _ : I => uniform (Fin 32)).prod fun _ => pi fun _ : Fd => QF).Pr
        (fun ω => e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + 43008)
      ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
  refine (entry_abstract μ z w hw0 hw2 QF XF hW1 hW2 hFmean hFM
    (M := 2050.99998066) (by norm_num) (V := 2838639495.5124) ?_ (by norm_num)
    X Qr hN hQ0 hX0 hX2 hQ
    (δF := 192871) (δt := 37656) (sX := 254883) (sQ := 567090) (binB := 43008) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_).trans ?_
  · have h : (23529 / 4 * 212992
        + 108 * 416 * (651091574514910429520658 / 18446743223306036809) : ℝ)
        ≤ 2838639495.5124 := by norm_num
    linarith
  · have h : (171 / 2 * 114688 + 108 * 224 * (2209760664406 / 4294967197) + 43008
        + 114688 / 4 + 1210582240 / 1024 + 192871 + 37656 + 254883 + 567090 : ℝ)
        = 3375362830429151595 / 137438950304 := by norm_num
    linarith
  · have hV0 : (0 : ℝ) ≤ 2 * ((1210582240 + 39879985.9776081) / 1024
        + Real.sqrt (114688 * (1210582240 + 39879985.9776081)) / 32 + 114688 / 4) := by
      positivity
    have hV1 : 2 * ((1210582240 + 39879985.9776081) / 1024
        + Real.sqrt (114688 * (1210582240 + 39879985.9776081)) / 32 + 114688 / 4)
        ≤ 2 * ((1210582240 + 39879985.9776081) / 1024 + 11975517.181855652 / 32
          + 114688 / 4) := by
      have := r1_bound
      linarith
    have hB := frac_mono hV0 hV1 (show (0 : ℝ) < 37656 ^ 2 by norm_num)
    exact (add_le_add (add_le_add (add_le_add tail_F_le hB) le_rfl) le_rfl).trans parts_sum

end EntryC1

section Core

variable {Γ ι D Ec : Type*} [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype Ec]
  [DecidableEq Ec] {I Fd DF : Type} [Fintype I] [DecidableEq I] [Fintype Fd] [DecidableEq Fd]
  [Fintype DF]

/-- **completeness-v2.md Lemma 5.4 under the coupled law, at C1.**

The law is a product: `γ` (L3 masks, L2 masks, binary cells; any law `Λ`), the centered digits
`x` (independent, centered, variance `85/4`, fourth moment at most `3 (85/4)²`), the L3 response
offset `u^(3)` (uniform on `[−16, 15]^I`) and the field cells of `S_4` (independent units `XF`).
The hypotheses on `G`, `a` and `Qr` are the linear-algebra facts of Step 5 about the fold and the
mask law:
* `hz`: `‖z_3‖²_w = ξᵀ G ξ + 2 Σ_j ξ_j a_j + Q`;
* `hD`: Step 5a, `σ² tr G = D = 31 · 392 · σ² · 4,688` for every mask;
* `hG`: Step 5b after the average over the masks;
* `hdep`, `hn`: Step 5c, a coefficient `a_j` reads only the digits of the columns `Rd` allows,
  never its own, and at most 5 columns are mutually readable with a given one;
* `hop`: Step 5c, `‖K_e‖_op ≤ 4 · 31² · m_e ≤ 38,440`;
* `hQ`: Step 5d.
The conclusion is the sum of the four tail terms; with the coupling cost `42,240 · 99 / 2^32`
it is the table value `T_4in ≤ 0.089525291961`. -/
theorem lemma54_coupled (Λ : FinProb Γ) (Q : ι → FinProb D) (ξ : D → ℝ)
    (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = 85 / 4)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * (85 / 4 : ℝ) ^ 2)
    (G : Γ → ι → ι → ℝ) (a : Γ → (ι → D) → ι → ℝ) (Qr : Γ → (ι → D) → ℝ)
    (z : Γ × (ι → D) → I → ℤ) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw2 : ∀ i, w i ≤ 2)
    (hW1 : ∑ i, w i = 114688) (hW2 : ∑ i, w i ^ 2 = 212992)
    (hz : ∀ p, ∑ i, w i * (z p i : ℝ) ^ 2
      = ∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) + 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j
        + Qr p.1 p.2)
    (hD : ∀ γ, 85 / 4 * ∑ j, G γ j j = 1210582240) (hGs : ∀ γ j k, G γ j k = G γ k j)
    (hG : Λ.E (fun γ => ∑ j, ∑ k, G γ j k ^ 2) ≤ 60945032805.4761)
    (col : ι → Ec) (Rd : Ec → Ec → Prop) (hirr : ∀ e, ¬ Rd e e)
    (hdep : ∀ γ j l, ¬ Rd (col j) (col l) → ∀ x d, a γ (Function.update x l d) j = a γ x j)
    (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ 5)
    (hop : ∀ γ x, ∑ j, a γ x j ^ 2 ≤ 38440 * Qr γ x) (hQ0 : ∀ γ x, 0 ≤ Qr γ x)
    (hQ : (Λ.prod fun _ => pi Q).E (fun p => Qr p.1 p.2) ≤ 39879985.9776081)
    (QF : FinProb DF) (XF : Fd → DF → ℝ)
    (hFmean : ∑ f, QF.E (XF f) ≤ 108 * 224 * (2209760664406 / 4294967197))
    (hFM : ∀ f d, XF f d - QF.E (XF f) ≤ 2050.99998066)
    (hFV : ∑ f, QF.Var (XF f) ≤ 108 * 416 * (651091574514910429520658 / 18446743223306036809))
    {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    (((Λ.prod fun _ => pi Q).prod fun _ => pi fun _ : I => uniform (Fin 32)).prod
        fun _ => pi fun _ : Fd => QF).Pr
        (fun ω => e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + 43008)
      ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
  have hXm := normX_mean Λ Q ξ G a hm1 hm2 hD fun γ j x d => hdep γ j j (hirr _) x d
  have hXs := normX_sq Λ Q ξ G a hm1 hm2 hm4 (by norm_num) hD hGs hG col Rd hirr hdep hn Qr
    (by norm_num) hop hQ
  have hXs' : (Λ.prod fun _ => pi Q).E (fun p => normX ξ 1210582240 G a p ^ 2)
      ≤ (7418961.029176903 + 25524876.707169098) ^ 2 :=
    hXs.trans (pow_le_pow_left₀ (by positivity) (add_le_add r2_bound r3_bound) 2)
  exact entry_C1 (Λ.prod fun _ => pi Q) z w hw0 hw2 hW1 hW2 QF XF hFmean hFM hFV
    (normX ξ 1210582240 G a) (fun p => Qr p.1 p.2)
    (fun p => (hz p).trans (normX_decomp ξ G a Qr p)) (fun p => hQ0 _ _) hXm hXs' hQ he4

end Core

end L4

end AkitaOffset

