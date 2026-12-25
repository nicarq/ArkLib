/-! ## Steps 0, 1, 2, 3 and 6 of Lemma 5.4 on the model: `C1.Row4in` from the law of `‖z_3‖²_w` -/

namespace Chain

namespace FinProb

theorem uniform_Pr_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (B : β → Prop) : (uniform α).Pr (fun a => B (e a)) = (uniform β).Pr B := by
  unfold Pr
  rw [uniform_E, uniform_E, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun b => if B b then (1 : ℝ) else 0)

theorem Pr_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (μ : FinProb α)
    (U : FinProb β) (Φ : FinProb γ) (A : α → β → γ → Prop) :
    ((μ.prod fun _ => U).prod fun _ => Φ).Pr (fun t => A t.1.1 t.1.2 t.2)
      = μ.E (fun a => U.E fun b => Φ.Pr fun c => A a b c) := by
  rw [Pr_prod, E_prod]

end FinProb

end Chain

namespace AkitaOffset

namespace C1

open OffsetDigit Chain Chain.FinProb L4

/-- The logical weight of coefficient `k` as a real number. -/
def wL (k : Fin 128) : ℝ := ((wLog k.val : ℤ) : ℝ)

/-- The energy of the seven base-32 digits of a field element (layout L6, L8). -/
def f32 (v : Zq) : ℝ := ∑ d ∈ range 7, ((digit 32 7 (fieldRep 32 7 v) d : ℤ) : ℝ) ^ 2

theorem wL_nonneg (k : Fin 128) : 0 ≤ wL k := by
  unfold wL
  exact_mod_cast wLog_nonneg k.val

theorem wL_le_two (k : Fin 128) : wL k ≤ 2 := by
  unfold wL wLog
  split_ifs <;> norm_num

theorem sum_wL : ∑ k : Fin 128, wL k = 224 := by
  unfold wL
  exact_mod_cast sum_wLog

theorem sum_wL_sq : ∑ k : Fin 128, wL k ^ 2 = 416 := by
  unfold wL
  exact_mod_cast sum_wLog_sq

theorem sum_wL_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wL i.2 = n * 224 := by
  rw [Fintype.sum_prod_type]
  simp [sum_wL]

theorem sum_wL_sq_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wL i.2 ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  simp [sum_wL_sq]

theorem cellE_cast (c : Fin 128 → ℤ) :
    ((cellE c : ℤ) : ℝ) = ∑ k : Fin 128, wL k * ((c k : ℤ) : ℝ) ^ 2 := by
  unfold cellE wL
  push_cast
  rfl

/-- **Step 1 on the model**: `E(S_4) ≤ U + H + Φ_4 + 43,008` for `y_3 = z + (o − 16)`. -/
theorem E4_le (bl : BinLay) (z : Fin 512 → Fin 128 → ℤ) (o : Fin 512 → Fin 128 → Fin 32)
    (c : Offs 96 384 × Offs 12 384) :
    E4 bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)
      ≤ ∑ i : Fin 512 × Fin 128, wL i.2 * lowSq (z i.1 i.2) (o i.1 i.2)
        + ∑ i : Fin 512 × Fin 128, wL i.2 * topSq (z i.1 i.2) (o i.1 i.2)
        + (∑ x : Fin 12 × Fin 128, wL x.2 * f32 (c.2.1 x.1 x.2)
          + ∑ x : Fin 96 × Fin 128, wL x.2 * f32 (c.1.1 x.1 x.2))
        + 43008 := by
  unfold E4
  rw [energy_eq]
  have h := energy4_le bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)
  have hA : ((∑ p : Fin 512,
        (cellE (fun k => lowDigit 32
            ((mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).y p k))
          + cellE (fun k => top 32
            ((mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).y p k))) : ℤ) : ℝ)
      = ∑ i : Fin 512 × Fin 128, wL i.2 * lowSq (z i.1 i.2) (o i.1 i.2)
        + ∑ i : Fin 512 × Fin 128, wL i.2 * topSq (z i.1 i.2) (o i.1 i.2) := by
    rw [Int.cast_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Int.cast_add, cellE_cast, cellE_cast]
    rfl
  have hB : ((∑ f : Fin (12 + 96), ∑ d ∈ range 7,
        cellE (fun k => digit 32 7 (fieldRep 32 7
          ((mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).fld f k)) d) : ℤ) : ℝ)
      = ∑ x : Fin 12 × Fin 128, wL x.2 * f32 (c.2.1 x.1 x.2)
        + ∑ x : Fin 96 × Fin 128, wL x.2 * f32 (c.1.1 x.1 x.2) := by
    rw [Fin.sum_univ_add, Int.cast_add, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Int.cast_sum, Int.cast_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun f _ => ?_
      have hf : (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).fld (Fin.castAdd 96 f)
          = c.2.1 f := by
        simp [mkWit]
      rw [Int.cast_sum]
      simp only [cellE_cast, hf, f32, mul_sum]
      exact sum_comm
    · refine sum_congr rfl fun f _ => ?_
      have hf : (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).fld (Fin.natAdd 12 f)
          = c.1.1 f := by
        simp [mkWit]
      rw [Int.cast_sum]
      simp only [cellE_cast, hf, f32, mul_sum]
      exact sum_comm
  have h' := (Int.cast_le (R := ℝ)).2 h
  rw [Int.cast_add, Int.cast_add, hA, hB] at h'
  exact h'.trans (le_of_eq (by norm_num))

/-- The history that fixes `z_3`: the field cells of `S_3`, the L2 attempt and the L3 challenge. -/
abbrev H3 : Type := (Ph 2 × At 2) × (Fin 12 → Fin (2 ^ 129))

/-- The coordinates of `z_3`. -/
abbrev I3 : Type := Fin 512 × Fin 128

/-- The field coefficients of `S_4`: 12 openings and 96 images. -/
abbrev Fd4 : Type := (Fin 12 × Fin 128) ⊕ (Fin 96 × Fin 128)

/-- The scalars of the binary cells of `S_4`. -/
abbrev Jk4 : Type := (Fin 384 → Zq) × (Fin 384 → Zq)

/-- The L3 fold `z_3` as a function of the history. -/
def z3 (bl3 : BinLay) (s : S2) (h : H3) (i : I3) : ℤ :=
  foldZ (fun r => mask31 (h.2 r).val) (cells lay3 bl3 (mkWit (y2 s h.1.2) h.1.1)) i.1 i.2

/-- The outputs of Steps 4 and 5 of Lemma 5.4 for a fold `z` under the uniform law of its
history: a coupled law `μ'` and fold `z'` at total variation `42,240·99/2^32` from the real one
(Step 4), under which `‖z'‖²_w = 1,210,582,240 + X + Qr` with `E X = 0`,
`‖X‖_2 ≤ 7,418,961.03 + 25,524,876.71`, `Qr ≥ 0` and `E Qr ≤ 39,879,985.98` (Step 5). -/
def NormLaw {H : Type} [Fintype H] [Nonempty H] (z : H → I3 → ℤ) : Prop :=
  ∃ (H' : Type) (_ : Fintype H') (μ' : FinProb H') (z' : H' → I3 → ℤ) (X Qr : H' → ℝ),
    (∀ f : (I3 → ℤ) → ℝ, (∀ ζ, 0 ≤ f ζ) → (∀ ζ, f ζ ≤ 1) →
      (uniform H).E (fun h => f (z h)) ≤ μ'.E (fun h => f (z' h)) + 42240 * 99 / 2 ^ 32) ∧
    (∀ h, ∑ i : I3, wL i.2 * (z' h i : ℝ) ^ 2 = 1210582240 + X h + Qr h) ∧
    (∀ h, 0 ≤ Qr h) ∧ μ'.E X = 0 ∧
    μ'.E (fun h => X h ^ 2) ≤ (7418961.029176903 + 25524876.707169098) ^ 2 ∧
    μ'.E Qr ≤ 39879985.9776081

/-- The sample space of row T_4in, reordered: history, `o^(3)`, field coefficients of `S_4`,
binary scalars of `S_4`. -/
def reorg : ((Ph 2 × At 2) × (Ph 3 × At 3))
    ≃ ((H3 × (I3 → Fin 32)) × (Fd4 → Zq)) × Jk4 where
  toFun w := ((((w.1, w.2.2.1), fun i => w.2.2.2 i.1 i.2),
    Sum.elim (fun x => w.2.1.2.1 x.1 x.2) (fun x => w.2.1.1.1 x.1 x.2)), (w.2.1.1.2, w.2.1.2.2))
  invFun t := (t.1.1.1.1, (((fun f k => t.1.2 (Sum.inr (f, k)), t.2.1),
    (fun f k => t.1.2 (Sum.inl (f, k)), t.2.2)), (t.1.1.1.2, fun p k => t.1.1.2 (p, k))))
  left_inv _ := rfl
  right_inv t := Prod.ext (Prod.ext rfl (funext fun x => by cases x <;> rfl)) rfl

/-- The weight of a field coefficient of `S_4`. -/
def wF : Fd4 → ℝ := Sum.elim (fun x => wL x.2) (fun x => wL x.2)

/-- `U`: the weighted energy of the low digits of `y_3 = ζ + (o − 16)`. Irreducible, as are
`topE` and `fldE`, so that elaboration never unfolds a sum over 65,536 coordinates. -/
@[irreducible] def lowE (ζ : I3 → ℤ) (o : I3 → Fin 32) : ℝ :=
  ∑ i : I3, wL i.2 * lowSq (ζ i) (o i)

/-- `H`: the weighted energy of the top digits of `y_3`. -/
@[irreducible] def topE (ζ : I3 → ℤ) (o : I3 → Fin 32) : ℝ :=
  ∑ i : I3, wL i.2 * topSq (ζ i) (o i)

/-- `Φ_4`: the weighted energy of the field digits of `S_4`. -/
@[irreducible] def fldE (φ : Fd4 → Zq) : ℝ := ∑ f, wF f * f32 (φ f)

theorem lowE_eq (ζ : I3 → ℤ) (o : I3 → Fin 32) :
    lowE ζ o = ∑ i : I3, wL i.2 * lowSq (ζ i) (o i) := by
  unfold lowE
  rfl

theorem topE_eq (ζ : I3 → ℤ) (o : I3 → Fin 32) :
    topE ζ o = ∑ i : I3, wL i.2 * topSq (ζ i) (o i) := by
  unfold topE
  rfl

theorem fldE_eq (φ : Fd4 → Zq) : fldE φ = ∑ f, wF f * f32 (φ f) := by
  unfold fldE
  rfl

/-- The upper bound of Step 1 exceeds the threshold. -/
def G4 (e4 : ℝ) (ζ : I3 → ℤ) (o : I3 → Fin 32) (φ : Fd4 → Zq) : Prop :=
  e4 < lowE ζ o + topE ζ o + fldE φ + 43008

theorem E4_G4 (bl : BinLay) (z : Fin 512 → Fin 128 → ℤ) (o : Fin 512 → Fin 128 → Fin 32)
    (c : Offs 96 384 × Offs 12 384) {e4 : ℝ}
    (h : e4 < E4 bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)) :
    G4 e4 (fun i => z i.1 i.2) (fun i => o i.1 i.2)
      (Sum.elim (fun x => c.2.1 x.1 x.2) (fun x => c.1.1 x.1 x.2)) := by
  have h1 : E4 bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)
      ≤ lowE (fun i => z i.1 i.2) (fun i => o i.1 i.2)
        + topE (fun i => z i.1 i.2) (fun i => o i.1 i.2)
        + fldE (Sum.elim (fun x => c.2.1 x.1 x.2) (fun x => c.1.1 x.1 x.2)) + 43008 := by
    rw [lowE_eq, topE_eq, fldE_eq, Fintype.sum_sum_type]
    exact E4_le bl z o c
  exact lt_of_lt_of_le h h1

/-- `G4` is the event of `entry_C1`. -/
theorem G4_event {H : Type*} (e4 : ℝ) (z : H → I3 → ℤ) :
    (fun ω : (H × (I3 → Fin 32)) × (Fd4 → Zq) => G4 e4 (z ω.1.1) ω.1.2 ω.2)
      = fun ω => e4 < ∑ i : I3, wL i.2 * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i : I3, wL i.2 * topSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ f, wF f * f32 (ω.2 f) + 43008 := by
  funext ω
  unfold G4
  rw [lowE_eq, topE_eq, fldE_eq]

/-- The probability of `G4` over `o^(3)` and the field coefficients, given the fold. -/
def g4 (e4 : ℝ) (ζ : I3 → ℤ) : ℝ :=
  (pi fun _ : I3 => uniform (Fin 32)).E fun o => (pi fun _ : Fd4 => uniform Zq).Pr fun φ =>
    G4 e4 ζ o φ

theorem y3_eq (bl3 : BinLay) (s : S2) (w : (Ph 2 × At 2) × (Ph 3 × At 3)) :
    y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2
      = fun p k => z3 bl3 s (w.1, w.2.2.1) (p, k) + (((w.2.2.2 p k).val : ℤ) - 16) := by
  funext p k
  unfold y3 z3
  rfl

/-- **Row T_4in from Steps 4 and 5.** Given the slice-11 law of the seven base-32 digits of a
uniform field element and the outputs of Steps 4 and 5 for `z_3` (`NormLaw`), the row holds with
`E*_4 ≥ 3375362830429151595/137438950304` and the table value `0.089525291961`. -/
theorem row4in_of_normLaw
    (hmean : (uniform Zq).E f32 = 2209760664406 / 4294967197)
    (hvar : (uniform Zq).Var f32 ≤ 651091574514910429520658 / 18446743223306036809)
    (hmax : ∀ v, f32 v ≤ 1540)
    (hz : ∀ (bl3 : BinLay) (s : S2), NormLaw (z3 bl3 s))
    {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    Row4in e4 0.089525291961 := by
  intro bl3 bl4 s
  obtain ⟨H', _, μ', z', X, Qr, htv, hN, hQ0, hX0, hX2, hQ⟩ := hz bl3 s
  have hstep : ∀ w, E4loc bl3 bl4 e4 s w →
      G4 e4 (z3 bl3 s (reorg w).1.1.1) (reorg w).1.1.2 (reorg w).1.2 := by
    intro w hw
    have h3 : e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2) w.2.1) := hw.2.2
    rw [y3_eq] at h3
    exact E4_G4 bl4 (fun p k => z3 bl3 s (w.1, w.2.2.1) (p, k)) w.2.2.2 w.2.1 h3
  have hwF0 : ∀ f, 0 ≤ wF f := by
    rintro (x | x) <;> exact wL_nonneg _
  have hwF2 : ∀ f, wF f ≤ 2 := by
    rintro (x | x) <;> exact wL_le_two _
  have hWF1 : ∑ f, wF f = 108 * 224 := by
    rw [Fintype.sum_sum_type]
    unfold wF
    show ∑ x : Fin 12 × Fin 128, wL x.2 + ∑ x : Fin 96 × Fin 128, wL x.2 = _
    rw [sum_wL_prod, sum_wL_prod]
    norm_num
  have hWF2 : ∑ f, wF f ^ 2 = 108 * 416 := by
    rw [Fintype.sum_sum_type]
    unfold wF
    show ∑ x : Fin 12 × Fin 128, wL x.2 ^ 2 + ∑ x : Fin 96 × Fin 128, wL x.2 ^ 2 = _
    rw [sum_wL_sq_prod, sum_wL_sq_prod]
    norm_num
  obtain ⟨hF1, hF2, hF3⟩ := field_units (uniform Zq) f32 wF hwF0 hwF2 hWF1 hWF2 hmean hvar hmax
  have hW1 : ∑ i : I3, wL i.2 = 114688 := by
    rw [sum_wL_prod]
    norm_num
  have hW2 : ∑ i : I3, wL i.2 ^ 2 = 212992 := by
    rw [sum_wL_sq_prod]
    norm_num
  have hcore := entry_C1 μ' z' (fun i : I3 => wL i.2) (fun i => wL_nonneg i.2)
    (fun i => wL_le_two i.2) hW1 hW2 (uniform Zq) (fun f v => wF f * f32 v) hF1 hF2 hF3 X Qr hN
    hQ0 hX0 hX2 hQ he4
  have hg0 : ∀ ζ, 0 ≤ g4 e4 ζ := fun ζ => E_nonneg _ fun _ => Pr_nonneg _ _
  have hg1 : ∀ ζ, g4 e4 ζ ≤ 1 := fun ζ => E_le_of_le _ fun _ => Pr_le_one _ _
  have hT : uniform (((H3 × (I3 → Fin 32)) × (Fd4 → Zq)) × Jk4)
      = (((uniform H3).prod fun _ => pi fun _ : I3 => uniform (Fin 32)).prod
          fun _ => pi fun _ : Fd4 => uniform Zq).prod fun _ => uniform Jk4 := by
    rw [pi_eq_piD, pi_eq_piD, piD_uniform, piD_uniform, prod_uniform, prod_uniform,
      prod_uniform]
  have hreal : (uniform ((Ph 2 × At 2) × (Ph 3 × At 3))).Pr (E4loc bl3 bl4 e4 s)
      ≤ (uniform H3).E fun h => g4 e4 (z3 bl3 s h) := by
    have hm : (uniform ((Ph 2 × At 2) × (Ph 3 × At 3))).Pr (E4loc bl3 bl4 e4 s)
        ≤ (uniform ((Ph 2 × At 2) × (Ph 3 × At 3))).Pr
          (fun w => G4 e4 (z3 bl3 s (reorg w).1.1.1) (reorg w).1.1.2 (reorg w).1.2) :=
      Pr_mono _ hstep
    refine hm.trans (le_of_eq ?_)
    rw [uniform_Pr_equiv reorg
      (fun t : ((H3 × (I3 → Fin 32)) × (Fd4 → Zq)) × Jk4 => G4 e4 (z3 bl3 s t.1.1.1) t.1.1.2 t.1.2),
      hT]
    rw [Pr_prod_fst _ _
      (fun u : (H3 × (I3 → Fin 32)) × (Fd4 → Zq) => G4 e4 (z3 bl3 s u.1.1) u.1.2 u.2)]
    exact Pr_three (uniform H3) _ _ (fun a o φ => G4 e4 (z3 bl3 s a) o φ)
  have hcoup : μ'.E (fun h => g4 e4 (z' h)) ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
    refine (Pr_three μ' _ _ (fun a o φ => G4 e4 (z' a) o φ)).symm.le.trans ?_
    rw [G4_event e4 z']
    exact hcore
  have h2 := htv (g4 e4) hg0 hg1
  unfold uPr
  rw [← uniform_Pr]
  linarith

end C1

end AkitaOffset

