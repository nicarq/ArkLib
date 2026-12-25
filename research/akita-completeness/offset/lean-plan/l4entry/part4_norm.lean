/-! ## Step 5 of Lemma 5.4 on a product space: `‖z_3‖²_w = D + X + Q`

`γ` holds everything but the centered digits (the L3 masks, the L2 masks, the binary cells), with
any law `Λ`; `x` holds the centered digits `ξ`, independent of `γ` and of each other. The weighted
norm is `ξᵀ G_γ ξ + 2 Σ_j ξ_j a_j + Q`. -/

namespace Chain

namespace FinProb

section Norm

variable {Γ ι D Ec : Type*} [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype Ec]
  [DecidableEq Ec]

/-- `X = Ξ − D + 2 Σ_e T_e` of Step 5e. -/
def normX (ξ : D → ℝ) (Dc : ℝ) (G : Γ → ι → ι → ℝ) (a : Γ → (ι → D) → ι → ℝ)
    (p : Γ × (ι → D)) : ℝ :=
  (∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) - Dc) + 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j

variable (Λ : FinProb Γ) (Q : ι → FinProb D) (ξ : D → ℝ) {s Dc : ℝ}
  (G : Γ → ι → ι → ℝ) (a : Γ → (ι → D) → ι → ℝ)

/-- Steps 5a and 5c: `E X = 0`. -/
theorem normX_mean (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hD : ∀ γ, s * ∑ j, G γ j j = Dc)
    (hself : ∀ γ j x d, a γ (Function.update x j d) j = a γ x j) :
    (Λ.prod fun _ => pi Q).E (normX ξ Dc G a) = 0 := by
  rw [E_prod]
  have h : ∀ γ, (pi Q).E (fun x => normX ξ Dc G a (γ, x)) = 0 := by
    intro γ
    show (pi Q).E (fun x => (∑ j, ∑ k, G γ j k * (ξ (x j) * ξ (x k)) - Dc)
      + 2 * ∑ j, ξ (x j) * a γ x j) = 0
    rw [E_add, E_const_mul, E_cross Q ξ hm1 (a γ) (hself γ), ← hD γ,
      E_quadForm Q ξ hm1 hm2 (G γ)]
    ring
  simp only [h]
  exact E_const _ 0

/-- Steps 5b, 5c and 5e: `E X² ≤ (sd(Ξ) + 2 sd(ΣT))²`. -/
theorem normX_sq (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * s ^ 2) (hs : 0 ≤ s)
    (hD : ∀ γ, s * ∑ j, G γ j j = Dc) (hGs : ∀ γ j k, G γ j k = G γ k j)
    {κ : ℝ} (hG : Λ.E (fun γ => ∑ j, ∑ k, G γ j k ^ 2) ≤ κ)
    (col : ι → Ec) (Rd : Ec → Ec → Prop) (hirr : ∀ e, ¬ Rd e e)
    (hdep : ∀ γ j l, ¬ Rd (col j) (col l) → ∀ x d, a γ (Function.update x l d) j = a γ x j)
    {n : ℕ} (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ n)
    (Qr : Γ → (ι → D) → ℝ) {Kop EQ : ℝ} (hK : 0 ≤ Kop)
    (hop : ∀ γ x, ∑ j, a γ x j ^ 2 ≤ Kop * Qr γ x)
    (hQ : (Λ.prod fun _ => pi Q).E (fun p => Qr p.1 p.2) ≤ EQ) :
    (Λ.prod fun _ => pi Q).E (fun p => normX ξ Dc G a p ^ 2)
      ≤ (Real.sqrt (2 * s ^ 2 * κ) + Real.sqrt (4 * (n * (s * (Kop * EQ))))) ^ 2 := by
  refine E_add_sq_le _ (fun p : Γ × (ι → D) => ∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) - Dc)
    (fun p => 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j) ?_ ?_
  · rw [E_prod]
    refine (Λ.E_mono fun γ => ?_).trans
      ((E_const_mul Λ (2 * s ^ 2) _).le.trans (mul_le_mul_of_nonneg_left hG (by positivity)))
    show (pi Q).E (fun x => (∑ j, ∑ k, G γ j k * (ξ (x j) * ξ (x k)) - Dc) ^ 2) ≤ _
    rw [← hD γ]
    exact E_quadForm_sq Q ξ hm1 hm2 hm4 (G γ) (hGs γ)
  · rw [E_prod]
    have h1 : ∀ γ, (pi Q).E (fun x => (2 * ∑ j, ξ (x j) * a γ x j) ^ 2)
        ≤ 4 * (n * (s * (Kop * (pi Q).E (Qr γ)))) := by
      intro γ
      have h2 : (fun x => (2 * ∑ j, ξ (x j) * a γ x j) ^ 2)
          = fun x => 4 * (∑ j, ξ (x j) * a γ x j) ^ 2 := by
        funext x
        ring
      rw [h2, E_const_mul]
      have h3 := E_cross_sq Q ξ hm1 hm2 col Rd hirr (a γ) (hdep γ) hn
      have h4 : (pi Q).E (fun x => ∑ j, a γ x j ^ 2) ≤ Kop * (pi Q).E (Qr γ) :=
        ((pi Q).E_mono (hop γ)).trans_eq (E_const_mul _ _ _)
      have h5 : (n : ℝ) * (s * (pi Q).E (fun x => ∑ j, a γ x j ^ 2))
          ≤ n * (s * (Kop * (pi Q).E (Qr γ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hs) (Nat.cast_nonneg n)
      linarith
    refine (Λ.E_mono h1).trans ?_
    have h6 : (fun γ => 4 * (n * (s * (Kop * (pi Q).E (Qr γ)))))
        = fun γ => 4 * n * s * Kop * (pi Q).E (Qr γ) := by
      funext γ
      ring
    rw [h6, E_const_mul]
    rw [E_prod] at hQ
    have h7 : 4 * (n : ℝ) * s * Kop * Λ.E (fun γ => (pi Q).E (Qr γ))
        ≤ 4 * n * s * Kop * EQ :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    linarith

omit [Fintype Γ] [DecidableEq ι] [Fintype D] in
/-- The decomposition `ξᵀGξ + 2 Σ ξ_j a_j + Q = D + X + Q`. -/
theorem normX_decomp (Qr : Γ → (ι → D) → ℝ) (p : Γ × (ι → D)) :
    ∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) + 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j
      + Qr p.1 p.2 = Dc + normX ξ Dc G a p + Qr p.1 p.2 := by
  unfold normX
  ring

end Norm

end FinProb

end Chain

