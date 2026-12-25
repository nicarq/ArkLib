import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks
import part6_rows
import part7_xtail
import part8_top
import part9a_tools
import part9b_class

/-! ## The bound of one coefficient of one position -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

theorem GY_nonneg (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (c : ℝ)
    (M : Fin 30 → Fin 128 → ℤ) (u : Fin 2 → Fin 128 → Fin 256) (c₀ c₁ : Fin 128 → ℤ) :
    0 ≤ GY k S c M u c₀ c₁ := by
  unfold GY
  exact mul_nonneg (ind_nonneg _) (Real.exp_pos _).le

/-- **One coefficient of one position.** The rows under the position are two top rows, four low
rows, `nF` field rows and `nb` further rows, as the hypotheses `hT`, `hL`, `hF`, `hB` say. If the
low and field rows with the offset have the tail `C e^{-h (v - θ)}` in the direction `sg`, and
each further row has moment at most `Bn`, then the event that L2 passes, the L3 masks are in the
cylinders `0..7` and the coefficient is at least `θ` in the direction `sg` has probability at most
`C Ψ Bn^nb`. -/
theorem class_bound (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (k : Fin 128) {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024)
    (heI : Function.Injective (Sum.elim eT eL)) (δ : Fin 4 → Fin 2)
    (fe : Fin nF → Fin (30 + 300)) (hfe : Function.Injective fe) (d : Fin 8)
    (bcell : Fin nb → Bins → Fin 128 → ℤ)
    (hT : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
        fun j => digit 16 3 (y2 s a2 (eT m) j) 2)
    (hL : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin 4),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
        fun j => digit 16 3 (y2 s a2 (eL i) j) (δ i).val)
    (hF : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nF),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))) = fCell d (fldOf φ (fe i)))
    (hB : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nb),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i))) = bcell i (φ.1.2, φ.2.2))
    {h Ψq : ℚ}
    (hh : (h, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
      (h, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
      (h, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496))
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) (θ : ℤ) (C Bn : ℝ) (hC : 0 ≤ C)
    (hBn : ∀ (i : Fin nb) (β : Bins), ∑ c : Fin (2 ^ 129),
      Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 c.val) (bcell i β) : ℤ) : ℝ)) ≤ 2 ^ 129 * Bn)
    (hXc : ∀ (z : Fin 4 → Fin 128 → ℤ) (v : ℤ),
      ∑ x : Xz nF, ind (EX x ∧ v ≤ sg * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ≤
        Fintype.card (Xz nF) * (C * Real.exp (-((h : ℝ) * ((v : ℝ) - θ))))) :
    uPr Om3 (fun w => ok2 s w.1.2 ∧ Early w.2.1 ∧
      θ ≤ sg * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) ≤ C * ((Ψq : ℝ) * Bn ^ nb) := by
  let A : Bins × (Tb nb × Xu nF) → Prop := fun t =>
    LgT s eT t.2.1.1 ∧ EX (zipX nF t.2.2) ∧
      θ ≤ sg * (YtT k s eT t.2.1.1 + YbT k bcell t.1 t.2.1.2) + sg * XvT k s eL δ d t.2.1.1 t.2.2
  have hsub : ∀ w : Om3, (ok2 s w.1.2 ∧ Early w.2.1 ∧
      θ ≤ sg * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) → A (proj ρ eT eL fe p k w) := by
    rintro ⟨⟨φ, a2⟩, a3⟩ ⟨hok, hE, hθ⟩
    refine ⟨?_, ⟨⟨fun i => hE _, fun i => hE _⟩, trivial⟩, ?_⟩
    · intro m j
      have e := tcM_eq s eT a2 m j
      have hy : -2184 ≤ y2 s a2 (eT m) j ∧ y2 s a2 (eT m) j ≤ 1911 := hok (eT m) j
      have key : -8 ≤ tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m j ∧
          tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m j ≤ 7 := by
        rw [e, digit3_two]
        omega
      exact key
    · have hv := link_value bl s p k ρ eT eL δ fe d bcell φ a2 a3 (hT φ a2) (hL φ a2) (hF φ a2)
        (hB φ a2) hE
      have hθ' : θ ≤ sg * y3 bl (mkWit (y2 s a2) φ) a3 p k := hθ
      rw [hv, mul_add] at hθ'
      exact hθ'
  have hbal : Bal (proj ρ eT eL fe p k : Om3 → Bins × (Tb nb × Xu nF)) :=
    bal_hom _ (proj_surj ρ eT eL heI fe hfe p k)
  refine ((uPr_mono hsub).trans (le_of_eq (hbal.uPr A))).trans ?_
  refine uPr_prod_le fun β => ?_
  have hsgR : ((sg : ℤ) : ℝ) = 1 ∨ ((sg : ℤ) : ℝ) = -1 := by
    rcases hsg with h1 | h1 <;> simp [h1]
  have hX : ∀ (ω : Tb nb) (v : ℤ),
      ∑ x : Xu nF, ind (EX (zipX nF x) ∧ v ≤ sg * XvT k s eL δ d ω.1 x) ≤
        Fintype.card (Xu nF) * (C * Real.exp (-((h : ℝ) * ((v : ℝ) - θ)))) := by
    intro ω v
    have h1 := hXc (fun i => z2 s ω.1.1.1 (eL i)) v
    rw [Fintype.card_congr (zipX nF)]
    refine le_trans (le_of_eq ?_) h1
    exact (zipX nF).sum_comp (fun x' => ind (EX x' ∧
      v ≤ sg * ((mX k δ (fun i => z2 s ω.1.1.1 (eL i)) d x' : ℤ) - (496 * (4 + nF) + 16))))
  have hS : ∀ m r, ∑ x, cS s eT m r x ^ 2 ≤ 14336 := fun m r =>
    pack_energy_le _ fun j => cells2_mem s _ j
  have htop := top_moment hh hsgR k (cS s eT) hS
  have hbin : (∑ cb : Fin nb → Fin (2 ^ 129), ∏ i,
      Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ))) ≤
      (2 ^ 129 * Bn) ^ nb := by
    have e := prod_univ_sum (fun _ : Fin nb => (univ : Finset (Fin (2 ^ 129))))
      (fun i c => Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 c.val) (bcell i β) : ℤ) : ℝ)))
    rw [Fintype.piFinset_univ] at e
    rw [← e]
    refine (prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => (Real.exp_pos _).le)
      fun i _ => hBn i β).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  have hfac : ∀ (τ : Tp) (cb : Fin nb → Fin (2 ^ 129)), ind (LgT s eT τ) *
      Real.exp ((h : ℝ) * ((sg * (YtT k s eT τ + YbT k bcell β cb) : ℤ) : ℝ)) =
      GY k (cS s eT) ((sg : ℝ) * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
        (mask31 (τ.2 0).val) (mask31 (τ.2 1).val) *
      ∏ i, Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ)) := by
    intro τ cb
    have key : (h : ℝ) * ((sg * (YtT k s eT τ + YbT k bcell β cb) : ℤ) : ℝ) =
        (sg : ℝ) * (h : ℝ) * ((YtT k s eT τ : ℤ) : ℝ) +
        ∑ i, (sg : ℝ) * (h : ℝ) * ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ) := by
      unfold YbT
      push_cast
      rw [← mul_sum]
      ring
    rw [key, Real.exp_add, Real.exp_sum, ← mul_assoc]
    rfl
  have hY : ∑ ω : Tb nb, ind (LgT s eT ω.1) *
      Real.exp ((h : ℝ) * ((sg * (YtT k s eT ω.1 + YbT k bcell β ω.2) : ℤ) : ℝ)) ≤
      Fintype.card (Tb nb) * ((Ψq : ℝ) * Bn ^ nb) := by
    have step1 : ∑ ω : Tb nb, ind (LgT s eT ω.1) *
        Real.exp ((h : ℝ) * ((sg * (YtT k s eT ω.1 + YbT k bcell β ω.2) : ℤ) : ℝ)) =
        ∑ τ : Tp, ∑ cb : Fin nb → Fin (2 ^ 129),
          GY k (cS s eT) ((sg : ℝ) * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
            (mask31 (τ.2 0).val) (mask31 (τ.2 1).val) *
          ∏ i, Real.exp ((sg : ℝ) * (h : ℝ) *
            ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ)) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun τ _ => sum_congr rfl fun cb _ => hfac τ cb
    have hcard : (Fintype.card (Tb nb) : ℝ) = Fintype.card Tp * (2 ^ 129) ^ nb := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [step1, ← sum_mul_sum, hcard]
    calc (∑ τ : Tp, GY k (cS s eT) ((sg : ℝ) * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
            (mask31 (τ.2 0).val) (mask31 (τ.2 1).val)) *
          ∑ cb : Fin nb → Fin (2 ^ 129), ∏ i, Real.exp ((sg : ℝ) * (h : ℝ) *
            ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ))
        ≤ (Fintype.card Tp * (Ψq : ℝ)) * (2 ^ 129 * Bn) ^ nb :=
          mul_le_mul htop hbin
            (sum_nonneg fun cb _ => prod_nonneg fun i _ => (Real.exp_pos _).le)
            (le_trans (sum_nonneg fun τ _ => GY_nonneg _ _ _ _ _ _ _) htop)
      _ = Fintype.card Tp * (2 ^ 129) ^ nb * ((Ψq : ℝ) * Bn ^ nb) := by
          rw [mul_pow]
          ring
  exact hazard_avg (fun ω : Tb nb => LgT s eT ω.1)
    (fun ω => sg * (YtT k s eT ω.1 + YbT k bcell β ω.2)) (fun _ x => EX (zipX nF x))
    (fun ω x => sg * XvT k s eL δ d ω.1 x) θ (h : ℝ) C ((Ψq : ℝ) * Bn ^ nb) hC hX hY

/-! ### The tails from the kernel facts -/

theorem rho_nonneg (n : ℕ) : (0 : ℝ) ≤ (2 ^ 32 / qR) ^ n :=
  pow_nonneg (div_nonneg (by positivity) (by norm_num [qR])) _

theorem Xc_up (K : Pi3.Pi3Kernel) (nF rows : ℕ) (hr : 4 + nF = rows) (k : Fin 128)
    (δ : Fin 4 → Fin 2) (d : Fin 8) (h Cq : ℝ) (hh : 0 ≤ h) (hCq : 0 ≤ Cq)
    (hK : ∀ t : ℕ, (Pi3.upN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp (h * ((t : ℝ) - (496 * rows + 512 : ℕ))) ≤ Cq * (2 ^ (60 * rows) * 32 : ℕ))
    (z : Fin 4 → Fin 128 → ℤ) (v : ℤ) :
    ∑ x : Xz nF, ind (EX x ∧ v ≤ 1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ≤
      Fintype.card (Xz nF) * (((2 ^ 32 / qR) ^ (62 * nF) * Cq) *
        Real.exp (-(h * ((v : ℝ) - ((496 : ℤ) : ℝ))))) := by
  subst hr
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (v + (496 * (4 + nF) + 16)).toNat := ⟨_, rfl⟩
  have e : ∀ x : Xz nF, (EX x ∧ v ≤ 1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ↔
      (EX x ∧ t ≤ mX k δ z d x) := fun x => and_congr_right fun _ => by
    rw [one_mul]
    omega
  rw [sum_congr rfl fun x _ => congrArg ind (propext (e x))]
  refine (X_up K nF k δ z d t).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hk := hK t
  have hscale : ((2 ^ (60 * (4 + nF)) * 32 : ℕ) : ℝ) = 2 ^ (60 * (4 + nF)) * 32 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hscale] at hk
  have hpos : (0 : ℝ) < 2 ^ (60 * (4 + nF)) * 32 := by positivity
  have hE := Real.exp_pos (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ)))
  have h1 : (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32) ≤
      Cq * Real.exp (-(h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ)))) := by
    rw [Real.exp_neg, div_le_iff₀ hpos]
    calc (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ)
        = (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) *
            Real.exp (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ))) *
            (Real.exp (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ))))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hE.ne', mul_one]
      _ ≤ Cq * (2 ^ (60 * (4 + nF)) * 32) *
            (Real.exp (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ))))⁻¹ :=
          mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hE.le)
      _ = _ := by ring
  have h2 : Real.exp (-(h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ)))) ≤
      Real.exp (-(h * ((v : ℝ) - ((496 : ℤ) : ℝ)))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hh))
    have ht' : v + (496 * (4 + nF) + 16) ≤ (t : ℤ) := by omega
    have ht'' := (Int.cast_le (R := ℝ)).mpr ht'
    push_cast at ht'' ⊢
    linarith
  calc (2 ^ 32 / qR) ^ (62 * nF) * (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) /
        (2 ^ (60 * (4 + nF)) * 32)
      = (2 ^ 32 / qR) ^ (62 * nF) * ((Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) /
        (2 ^ (60 * (4 + nF)) * 32)) := by ring
    _ ≤ (2 ^ 32 / qR) ^ (62 * nF) * (Cq * Real.exp (-(h * ((v : ℝ) - ((496 : ℤ) : ℝ))))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCq)) (rho_nonneg _)
    _ = _ := by ring

theorem Xc_lo (K : Pi3.Pi3Kernel) (nF rows : ℕ) (hr : 4 + nF = rows) (k : Fin 128)
    (δ : Fin 4 → Fin 2) (d : Fin 8) (h Cq : ℝ) (hCq : 0 ≤ Cq)
    (hK : ∀ t : ℕ, (Pi3.loN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp (-h * ((t : ℝ) - (496 * rows - 513 : ℕ))) ≤ Cq * (2 ^ (60 * rows) * 32 : ℕ))
    (z : Fin 4 → Fin 128 → ℤ) (v : ℤ) :
    ∑ x : Xz nF, ind (EX x ∧ v ≤ -1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ≤
      Fintype.card (Xz nF) * (((2 ^ 32 / qR) ^ (62 * nF) * Cq) *
        Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ))))) := by
  subst hr
  have hrhs : (0 : ℝ) ≤ Fintype.card (Xz nF) * (((2 ^ 32 / qR) ^ (62 * nF) * Cq) *
      Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ))))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (rho_nonneg _) hCq)
      (Real.exp_pos _).le)
  by_cases hneg : (496 * (4 + nF) + 16 : ℤ) - v < 0
  · refine le_trans (le_of_eq (sum_eq_zero fun x _ => ind_false ?_)) hrhs
    rintro ⟨_, hx⟩
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ((496 * (4 + nF) + 16 : ℤ) - v).toNat := ⟨_, rfl⟩
    have e : ∀ x : Xz nF, (EX x ∧ v ≤ -1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ↔
        (EX x ∧ mX k δ z d x ≤ t) := fun x => and_congr_right fun _ => by omega
    rw [sum_congr rfl fun x _ => congrArg ind (propext (e x))]
    refine (X_lo K nF k δ z d t).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hk := hK t
    have hscale : ((2 ^ (60 * (4 + nF)) * 32 : ℕ) : ℝ) = 2 ^ (60 * (4 + nF)) * 32 := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hτ : ((496 * (4 + nF) - 513 : ℕ) : ℝ) = 496 * (4 + (nF : ℝ)) - 513 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have htZ : (t : ℤ) = 496 * (4 + nF) + 16 - v := by omega
    have htR : (t : ℝ) = 496 * (4 + (nF : ℝ)) + 16 - v := by
      have h' := congrArg (Int.cast (R := ℝ)) htZ
      push_cast at h'
      exact h'
    rw [hscale] at hk
    have hpos : (0 : ℝ) < 2 ^ (60 * (4 + nF)) * 32 := by positivity
    have hE := Real.exp_pos (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ)))
    have e2 : Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ)))) =
        (Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))))⁻¹ := by
      rw [← Real.exp_neg, hτ, htR]
      push_cast
      ring_nf
    have h1 : (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32) ≤
        Cq * Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ)))) := by
      rw [e2, div_le_iff₀ hpos]
      calc (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ)
          = (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) *
              Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))) *
              (Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hE.ne', mul_one]
        _ ≤ Cq * (2 ^ (60 * (4 + nF)) * 32) *
              (Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))))⁻¹ :=
            mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hE.le)
        _ = _ := by ring
    calc (2 ^ 32 / qR) ^ (62 * nF) * (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) /
          (2 ^ (60 * (4 + nF)) * 32)
        = (2 ^ 32 / qR) ^ (62 * nF) * ((Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) /
          (2 ^ (60 * (4 + nF)) * 32)) := by ring
      _ ≤ (2 ^ 32 / qR) ^ (62 * nF) * (Cq * Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left h1 (rho_nonneg _)
      _ = _ := by ring

end L3Row
