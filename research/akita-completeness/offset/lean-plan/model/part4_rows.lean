/-! ## The rows of the table of Section 7, the covering and the assembly

Each row of the table of `completeness-final.md` Section 7 is a named predicate `Row…` on the
answers of one or two stages. `C1.cover_rows` is `completeness-v2.md` Lemma 4.4, and
`C1.abortBoundIdeal_of_rows` is the assembly: the twelve row bounds and the per-search
proof-of-work bound imply `AbortBoundIdeal C1Ideal`. -/

theorem uPr_comp_le {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Bal f)
    {A : β → Prop} {B : α → Prop} {c : ℝ} (h : ∀ a, B a → A (f a)) (hc : uPr β A ≤ c) :
    uPr α B ≤ c :=
  (uPr_mono h).trans ((hf.uPr A).le.trans hc)

theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hp, h⟩
  · simp [hp] at h

theorem ite_none {α : Type} {p : Prop} [Decidable p] {a : α}
    (h : (if p then some a else none) = none) : ¬ p := by
  intro hp
  simp [hp] at h

theorem bind_ite_some {α β : Type} {o : Option α} {C : α → Prop} [∀ m, Decidable (C m)]
    {W : α → β} {b : β} (h : (o.bind fun m => if C m then some (W m) else none) = some b) :
    ∃ m, o = some m ∧ C m ∧ W m = b := by
  cases o with
  | none => simp at h
  | some m =>
    have h' : (if C m then some (W m) else none) = some b := h
    exact ⟨m, rfl, ite_some h'⟩

theorem bind_ite_none {α β : Type} {o : Option α} {C : α → Prop} [∀ m, Decidable (C m)]
    {W : α → β} (h : (o.bind fun m => if C m then some (W m) else none) = none) (m : α)
    (hm : o = some m) : ¬ C m := by
  subst hm
  have h' : (if C m then some (W m) else none) = none := h
  exact ite_none h'

namespace C1

abbrev i0 : Fin 7 := ⟨0, by norm_num⟩
abbrev i1 : Fin 7 := ⟨1, by norm_num⟩
abbrev i2 : Fin 7 := ⟨2, by norm_num⟩
abbrev i3 : Fin 7 := ⟨3, by norm_num⟩
abbrev i4 : Fin 7 := ⟨4, by norm_num⟩
abbrev i5 : Fin 7 := ⟨5, by norm_num⟩
abbrev i6 : Fin 7 := ⟨6, by norm_num⟩

/-- The layouts of the binary cells: bijections between cell coefficients and scalar bits. -/
abbrev BinLay : Type := Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32

/-! ### Energies, legality and admission -/

/-- `E(S_4)`: the physical energy of the 8 × 256 cells of `S_4`. -/
def E4 (bl : BinLay) (s : St 4) : ℝ := energy 2048 (cells lay4 bl s)

/-- `E(S_5)`: the physical energy of the 7 × 128 cells of `S_5`. -/
def E5 (s : St 5) : ℝ := energy 896 (cells lay5 noBin s)

/-- `E(S_T)`: the physical energy of the 5 × 128 cells of `S_T`. -/
def ET (s : St 6) : ℝ := energy 640 (cells lay5 noBin s)

/-- `S_4` is legal: the L3 range test passed on its response part. -/
def Legal4 (s : St 4) : Prop := InRange (-528) 495 s.y

/-- `S_5` is legal: the L4 range test passed on its response part. -/
def Legal5 (s : St 5) : Prop := InRange (-2080) 2015 s.y

/-- `S_T` is legal: the L5 range test passed on its response part. -/
def Legal6 (s : St 6) : Prop := InRange (-2080) 2015 s.y

/-- Definition A at L4 without (A1): the pool gives 8 masks (A2), the cap holds (A4) and the
tested value is in range (A3). -/
def adm4 (F : Filter) (bl : BinLay) (s : St 4) (a : At 4) : Prop :=
  ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197 ∧
    InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))

/-- Definition A at L5 without (A1). -/
def adm5 (F : Filter) (s : St 5) (a : At 5) : Prop :=
  ∃ m, poolMasks F 7 a.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
    InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- Definition A at T without (A1): pool, (T1) and (T2). -/
def admT (F : Filter) (s : St 6) (a : At 6) : Prop :=
  ∃ m, poolMasks F 5 a = some m ∧
    InRange (-32768) 32767 (foldZ (P := 128) m (cells lay5 noBin s)) ∧
    riceBits (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 8 * 24576 ∧
    normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370

/-- `π_5(S_5)`: the probability over one L5 attempt of `G_5` (the pool gives 7 masks, all in the
inner set `I`) and a range failure (completeness-v2.md Lemma 4.4). -/
def pi5 (F : Filter) (s : St 5) : ℝ :=
  uPr (At 5) fun a => ∃ m, poolMasks F 7 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
    ¬ InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- `S_5 ∈ 𝒮_5 = {E(S_5) ≤ E*_5 and π_5(S_5) ≤ θ_5}`. -/
def In5 (F : Filter) (e5 θ5 : ℝ) (s : St 5) : Prop := E5 s ≤ e5 ∧ pi5 F s ≤ θ5

/-! ### The events of the rows on the answers they read

Field cells enter as uniform values: the model adds the offsets of `Φ_h` to images that are
fixed before them, and `shiftEquiv` turns that into a change of variables. -/

/-- X3 on the cells of `S_3`, the L2 attempt and the L3 attempt: L2 passes and the L3 range
test fails. -/
def X3loc (bl : BinLay) (s : S2) (w : (Ph 2 × At 2) × At 3) : Prop :=
  ok2 s w.1.2 ∧ ¬ ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2

/-- 𝔈_4 on the cells of `S_3` and `S_4` and the L2 and L3 attempts: both pass and
`E(S_4) > E*_4`. -/
def E4loc (bl3 bl4 : BinLay) (e4 : ℝ) (s : S2) (w : (Ph 2 × At 2) × (Ph 3 × At 3)) : Prop :=
  ok2 s w.1.2 ∧ ok3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2 ∧
    e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2) w.2.1)

/-- Row ρ_0: for every unranking map and every root witness, one L0 attempt is rejected with
probability at most `ρ`. -/
def Row0 (ρ : ℝ) : Prop :=
  ∀ (U : L0Unrank) (s : S0), uPr (At 0) (fun a => ¬ ok0 U s a) ≤ ρ

/-- Row ρ_1: for every legal `S_1`. -/
def Row1 (ρ : ℝ) : Prop := ∀ s : S1, uPr (At 1) (fun a => ¬ ok1 s a) ≤ ρ

/-- Row ρ_2: for every legal `S_2`. -/
def Row2 (ρ : ℝ) : Prop := ∀ s : S2, uPr (At 2) (fun a => ¬ ok2 s a) ≤ ρ

/-- Row π_3: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`,
one L2 attempt and one L3 attempt. -/
def Row3 (π : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : S2), uPr ((Ph 2 × At 2) × At 3) (X3loc bl s) ≤ π

/-- Row T_4in: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`
and `S_4`, one L2 attempt and one L3 attempt. -/
def Row4in (e4 τ : ℝ) : Prop :=
  ∀ (bl3 bl4 : BinLay) (s : S2),
    uPr ((Ph 2 × At 2) × (Ph 3 × At 3)) (E4loc bl3 bl4 e4 s) ≤ τ

/-- Row T_4ex: for every filter, layout and legal `S_4` with `E(S_4) ≤ E*_4`, all 4,096
attempts are rejected with probability at most `τ`. -/
def Row4ex (e4 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Fin 4096 → At 4) (fun a => ∀ k, ¬ adm4 F bl s (a k)) ≤ τ

/-- Row T_5in, energy: for every legal `S_4` with `E(S_4) ≤ E*_4`, over uniform field cells of
`S_5` and the 4,096 attempts, the first admitted attempt gives `E(S_5) > E*_5`. -/
def Row5inE (e4 e5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧ e5 < E5 s5)
      ≤ τ

/-- Row T_5in, range state: the same with `π_5(S_5) > θ_5`. -/
def Row5inS (e4 θ5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧
        θ5 < pi5 F s5) ≤ τ

/-- Row T_5ex: for every legal `S_5 ∈ 𝒮_5`. -/
def Row5ex (e5 θ5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 5), Legal5 s → In5 F e5 θ5 s →
    uPr (Fin 4096 → At 5) (fun a => ∀ k, ¬ adm5 F s (a k)) ≤ τ

/-- Row T_Tin: for every legal `S_5 ∈ 𝒮_5`, over uniform field cells of `S_T` and the 4,096
attempts, the first admitted attempt gives `E(S_T) > x_T`. -/
def RowTin (e5 θ5 xT τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 5), Legal5 s → In5 F e5 θ5 s →
    uPr (Ph 5 × (Fin 4096 → At 5))
      (fun w => ∃ s6, firstSome 4096 (fun k => try5 F s w.1 (w.2 k)) = some s6 ∧ xT < ET s6)
      ≤ τ

/-- Row T_Tex: for every legal `S_T` with `E(S_T) ≤ x_T`. -/
def RowTex (xT τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 6), Legal6 s → ET s ≤ xT →
    uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT F s (a k)) ≤ τ

/-- Row δ: a field pool of the phase runs out or a tensor factor is zero. -/
def RowDelta (δ : ℝ) : Prop := uPr Front frontZF ≤ δ

/-- Section 6.4: one search at a target from 1 to 57 fails with probability at most `e`. -/
def RowPow (e : ℝ) : Prop :=
  ∀ g, 1 ≤ g → g ≤ 57 → uPr (Search g) (fun a => ¬ searchOK g a) ≤ e

/-! ### The events of the rows on a root phase -/

variable (x : Request) (g : Pre)

def sh2 (f : Front) (s : S2) : Ph 2 ≃ Ph 2 := shiftEquiv (x.imgT2 g f s) (x.imgE2 g f s)

def sh3 (f : Front) (s : St 3) : Ph 3 ≃ Ph 3 := shiftEquiv (x.imgT3 g f s) (x.imgE3 g f s)

def sh4 (f : Front) (s : St 4) : Ph 4 ≃ Ph 4 := shiftEquiv (x.imgT4 g f s) (x.imgE4 g f s)

def sh5 (f : Front) (s : St 5) : Ph 5 ≃ Ph 5 := shiftEquiv (x.imgT5 g f s) (x.imgE5 g f s)

/-- X0: the L0 attempt of the phase is rejected. -/
def X0 : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i0 (fun _ => True) fun _ s w => ¬ ok0 x.unrank0 s (w.2.2 0)

/-- X1: the chain's tests reach L1 and its attempt is rejected. -/
def X1 : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i1 (fun _ => True) fun _ s w => ¬ ok1 s (w.2.2 0)

/-- X2. -/
def X2 : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i2 (fun _ => True) fun _ s w => ¬ ok2 s (w.2.2 0)

/-- X3: the chain's tests reach L2, its L2 attempt passes and its L3 attempt is rejected. -/
def X3 : C1Spec.Phase → Prop :=
  C1Spec.Ev2 x g i2 i3 (fun _ => True) fun f s w2 w3 =>
    X3loc x.binLay3 s ((sh2 x g f s w2.1, w2.2.2 0), w3.2.2 0)

/-- 𝔈_4: the chain's tests reach L4 and `E(S_4) > E*_4`. -/
def XE4 (e4 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev2 x g i2 i3 (fun _ => True) fun f s w2 w3 =>
    E4loc x.binLay3 x.binLay4 e4 s
      ((sh2 x g f s w2.1, w2.2.2 0),
        (sh3 x g f (mkWit (y2 s (w2.2.2 0)) (sh2 x g f s w2.1)) w3.1, w3.2.2 0))

/-- The good inputs of L4. -/
def Good4 (e4 : ℝ) (s : St 4) : Prop := Legal4 s ∧ E4 x.binLay4 s ≤ e4

/-- The good inputs of L5. -/
def Good5 (e5 θ5 : ℝ) (s : St 5) : Prop := Legal5 s ∧ In5 x.filter e5 θ5 s

/-- The good inputs of T. -/
def Good6 (xT : ℝ) (s : St 6) : Prop := Legal6 s ∧ ET s ≤ xT

/-- 𝔛_4: the tests reach L4, `S_4` is legal with `E(S_4) ≤ E*_4`, and all 4,096 attempts are
rejected. -/
def XX4 (e4 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i4 (Good4 x e4) fun _ s w => ∀ k, ¬ adm4 x.filter x.binLay4 s (w.2.2 k)

/-- 𝔈_5, energy part: the tests reach L4 with `E(S_4) ≤ E*_4` and the kept attempt gives
`E(S_5) > E*_5`. -/
def XE5E (e4 e5 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i4 (Good4 x e4) fun f s w =>
    ∃ s5, firstSome _ (fun k => try4 x.filter x.binLay4 s (sh4 x g f s w.1) (w.2.2 k)) = some s5 ∧
      e5 < E5 s5

/-- 𝔈_5, range-state part: the kept attempt gives `π_5(S_5) > θ_5`. -/
def XE5S (e4 θ5 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i4 (Good4 x e4) fun f s w =>
    ∃ s5, firstSome _ (fun k => try4 x.filter x.binLay4 s (sh4 x g f s w.1) (w.2.2 k)) = some s5 ∧
      θ5 < pi5 x.filter s5

/-- 𝔛_5: the tests reach L5 with `S_5 ∈ 𝒮_5` and all attempts are rejected. -/
def XX5 (e5 θ5 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i5 (Good5 x e5 θ5) fun _ s w => ∀ k, ¬ adm5 x.filter s (w.2.2 k)

/-- 𝔈_T: the tests reach L5 with `S_5 ∈ 𝒮_5` and the kept attempt gives `E(S_T) > x_T`. -/
def XET (e5 θ5 xT : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i5 (Good5 x e5 θ5) fun f s w =>
    ∃ s6, firstSome _ (fun k => try5 x.filter s (sh5 x g f s w.1) (w.2.2 k)) = some s6 ∧
      xT < ET s6

/-- 𝔛_T: the tests reach T with `E(S_T) ≤ x_T` and all attempts are rejected. -/
def XXT (xT : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i6 (Good6 xT) fun _ s w => ∀ k, ¬ admT x.filter s (w.2.2 k)

/-! ### What the chain's tests give at each stage -/

theorem reach3 (p : C1Spec.Phase) (s3 : St 3)
    (h : C1Spec.reach x g p.1 3 (by norm_num) p.2 = some s3) :
    ∃ s2 : S2, C1Spec.reach x g p.1 2 (by norm_num) p.2 = some s2 ∧ ok2 s2 ((p.2 i2).2.2 0) ∧
      s3 = mkWit (y2 s2 ((p.2 i2).2.2 0)) (sh2 x g p.1 s2 (p.2 i2).1) := by
  obtain ⟨s2, h2, hk⟩ := (C1Spec.reach_succ x g p.1 2 (by norm_num) p.2 s3).1 h
  have hk' : (if ok2 s2 ((p.2 i2).2.2 0) then
      some (mkWit (y2 s2 ((p.2 i2).2.2 0)) (sh2 x g p.1 s2 (p.2 i2).1)) else none) = some s3 :=
    (C1Spec.kept_one x g p.1 2 s2 _ (show (2 : ℕ) ≤ 3 by norm_num)).symm.trans hk
  obtain ⟨hok, hs⟩ := ite_some hk'
  exact ⟨s2, h2, hok, hs.symm⟩

theorem reach4 (p : C1Spec.Phase) (s4 : St 4)
    (h : C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4) :
    ∃ s3 : St 3, C1Spec.reach x g p.1 3 (by norm_num) p.2 = some s3 ∧
      ok3 x.binLay3 s3 ((p.2 i3).2.2 0) ∧
      s4 = mkWit (y3 x.binLay3 s3 ((p.2 i3).2.2 0)) (sh3 x g p.1 s3 (p.2 i3).1) := by
  obtain ⟨s3, h3, hk⟩ := (C1Spec.reach_succ x g p.1 3 (by norm_num) p.2 s4).1 h
  have hk' : (if ok3 x.binLay3 s3 ((p.2 i3).2.2 0) then
      some (mkWit (y3 x.binLay3 s3 ((p.2 i3).2.2 0)) (sh3 x g p.1 s3 (p.2 i3).1)) else none)
      = some s4 :=
    (C1Spec.kept_one x g p.1 3 s3 _ (show (3 : ℕ) ≤ 3 by norm_num)).symm.trans hk
  obtain ⟨hok, hs⟩ := ite_some hk'
  exact ⟨s3, h3, hok, hs.symm⟩

theorem reach5 (p : C1Spec.Phase) (s5 : St 5)
    (h : C1Spec.reach x g p.1 5 (by norm_num) p.2 = some s5) :
    ∃ s4 : St 4, C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4 ∧
      firstSome _ (fun k => try4 x.filter x.binLay4 s4 (sh4 x g p.1 s4 (p.2 i4).1)
        ((p.2 i4).2.2 k)) = some s5 := by
  obtain ⟨s4, h4, hk⟩ := (C1Spec.reach_succ x g p.1 4 (by norm_num) p.2 s5).1 h
  exact ⟨s4, h4,
    (C1Spec.kept_all x g p.1 4 s4 _ (show ¬ (4 : ℕ) ≤ 3 by norm_num)).symm.trans hk⟩

theorem reach6 (p : C1Spec.Phase) (s6 : St 6)
    (h : C1Spec.reach x g p.1 6 (by norm_num) p.2 = some s6) :
    ∃ s5 : St 5, C1Spec.reach x g p.1 5 (by norm_num) p.2 = some s5 ∧
      firstSome _ (fun k => try5 x.filter s5 (sh5 x g p.1 s5 (p.2 i5).1)
        ((p.2 i5).2.2 k)) = some s6 := by
  obtain ⟨s5, h5, hk⟩ := (C1Spec.reach_succ x g p.1 5 (by norm_num) p.2 s6).1 h
  exact ⟨s5, h5,
    (C1Spec.kept_all x g p.1 5 s5 _ (show ¬ (5 : ℕ) ≤ 3 by norm_num)).symm.trans hk⟩

omit x g in
theorem try4_legal {F : Filter} {bl : BinLay} {s : St 4} {c : Ph 4} {a : At 4} {s5 : St 5}
    (h : try4 F bl s c a = some s5) : Legal5 s5 := by
  unfold try4 at h
  obtain ⟨m, -, hC, rfl⟩ := bind_ite_some h
  exact hC.2

omit x g in
theorem try5_legal {F : Filter} {s : St 5} {c : Ph 5} {a : At 5} {s6 : St 6}
    (h : try5 F s c a = some s6) : Legal6 s6 := by
  unfold try5 at h
  obtain ⟨m, -, hC, rfl⟩ := bind_ite_some h
  exact hC.2

omit x g in
theorem try4_none {F : Filter} {bl : BinLay} {s : St 4} {c : Ph 4} {a : At 4}
    (h : try4 F bl s c a = none) : ¬ adm4 F bl s a := by
  rintro ⟨m, hm, hC⟩
  unfold try4 at h
  exact bind_ite_none h m hm hC

omit x g in
theorem try5_none {F : Filter} {s : St 5} {c : Ph 5} {a : At 5}
    (h : try5 F s c a = none) : ¬ adm5 F s a := by
  rintro ⟨m, hm, hC⟩
  unfold try5 at h
  exact bind_ite_none h m hm hC

omit x g in
theorem tryT_none {F : Filter} {s : St 6} {a : At 6} (h : tryT F s a = none) :
    ¬ admT F s a := by
  rintro ⟨m, hm, hC⟩
  unfold tryT at h
  exact bind_ite_none h m hm hC

/-- The chain's tests reach L4 with `E(S_4) > E*_4`: that is 𝔈_4. -/
theorem XE4_of (e4 : ℝ) (p : C1Spec.Phase) (s4 : St 4)
    (h : C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4) (he : e4 < E4 x.binLay4 s4) :
    XE4 x g e4 p := by
  obtain ⟨s3, h3, hok3, rfl⟩ := reach4 x g p s4 h
  obtain ⟨s2, h2, hok2, rfl⟩ := reach3 x g p s3 h3
  exact Exists.intro s2 (And.intro h2 (And.intro trivial (And.intro hok2 (And.intro hok3 he))))

theorem legal4_of (p : C1Spec.Phase) (s4 : St 4)
    (h : C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4) : Legal4 s4 := by
  obtain ⟨s3, -, hok3, rfl⟩ := reach4 x g p s4 h
  exact hok3

/-- **completeness-v2.md Lemma 4.4 (covering).** A failing candidate chain lies in the union of
the twelve row events, for every choice of the thresholds `E*_4`, `E*_5`, `θ_5` and `x_T`. -/
theorem cover_rows (e4 e5 θ5 xT : ℝ) (p : C1Spec.Phase) (h : C1Spec.chain x g p = .fail) :
    X0 x g p ∨ X1 x g p ∨ X2 x g p ∨ X3 x g p ∨ XE4 x g e4 p ∨ XX4 x g e4 p ∨
      XE5E x g e4 e5 p ∨ XE5S x g e4 θ5 p ∨ XX5 x g e5 θ5 p ∨ XET x g e5 θ5 xT p ∨
      XXT x g xT p ∨ frontZF p.1 := by
  rcases C1Spec.cover x g p h with hz | ⟨⟨j, hj⟩, s, hr, hk⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr hz))))))))))
  interval_cases j
  · refine Or.inl (Exists.intro s (And.intro hr (And.intro trivial ?_)))
    exact ite_none (a := x.build1 g p.1 s ((p.2 i0).2.2 0))
      ((C1Spec.kept_one x g p.1 0 s _ (show (0 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
  · refine Or.inr (Or.inl (Exists.intro s (And.intro hr (And.intro trivial ?_))))
    exact ite_none (a := x.build2 g p.1 s (p.2 i1).1 ((p.2 i1).2.2 0))
      ((C1Spec.kept_one x g p.1 1 s _ (show (1 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
  · refine Or.inr (Or.inr (Or.inl (Exists.intro s (And.intro hr (And.intro trivial ?_)))))
    exact ite_none (a := mkWit (y2 s ((p.2 i2).2.2 0)) (sh2 x g p.1 s (p.2 i2).1))
      ((C1Spec.kept_one x g p.1 2 s _ (show (2 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
  · have hn : ¬ ok3 x.binLay3 s ((p.2 i3).2.2 0) :=
      ite_none (a := mkWit (y3 x.binLay3 s ((p.2 i3).2.2 0)) (sh3 x g p.1 s (p.2 i3).1))
        ((C1Spec.kept_one x g p.1 3 s _ (show (3 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
    obtain ⟨s2, h2, hok2, rfl⟩ := reach3 x g p s hr
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (Exists.intro s2 (And.intro h2 (And.intro trivial (And.intro hok2 hn)))))))
  · by_cases he : e4 < E4 x.binLay4 s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XE4_of x g e4 p s hr he)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s (And.intro hr (And.intro ⟨legal4_of x g p s hr, not_lt.1 he⟩ ?_))))))))
      have hk' : firstSome _ (fun k => try4 x.filter x.binLay4 s (sh4 x g p.1 s (p.2 i4).1)
          ((p.2 i4).2.2 k)) = none :=
        (C1Spec.kept_all x g p.1 4 s _ (show ¬ (4 : ℕ) ≤ 3 by norm_num)).symm.trans hk
      exact fun k => try4_none (firstSome_none _ _ hk' k)
  · obtain ⟨s4, h4, hf4⟩ := reach5 x g p s hr
    by_cases he : e4 < E4 x.binLay4 s4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XE4_of x g e4 p s4 h4 he)))))
    have hg4 : Good4 x e4 s4 := ⟨legal4_of x g p s4 h4, not_lt.1 he⟩
    by_cases he5 : e5 < E5 s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4 (Exists.intro s (And.intro hf4 he5)))))))))))
    by_cases hs5 : θ5 < pi5 x.filter s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4
          (Exists.intro s (And.intro hf4 hs5))))))))))))
    obtain ⟨k4, hk4⟩ := firstSome_some _ _ _ hf4
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Exists.intro s (And.intro hr (And.intro
        ⟨try4_legal hk4, not_lt.1 he5, not_lt.1 hs5⟩ ?_)))))))))))
    have hk' : firstSome _ (fun k => try5 x.filter s (sh5 x g p.1 s (p.2 i5).1)
        ((p.2 i5).2.2 k)) = none :=
      (C1Spec.kept_all x g p.1 5 s _ (show ¬ (5 : ℕ) ≤ 3 by norm_num)).symm.trans hk
    exact fun k => try5_none (firstSome_none _ _ hk' k)
  · obtain ⟨s5, h5, hf5⟩ := reach6 x g p s hr
    obtain ⟨s4, h4, hf4⟩ := reach5 x g p s5 h5
    by_cases he : e4 < E4 x.binLay4 s4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XE4_of x g e4 p s4 h4 he)))))
    have hg4 : Good4 x e4 s4 := ⟨legal4_of x g p s4 h4, not_lt.1 he⟩
    by_cases he5 : e5 < E5 s5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4
          (Exists.intro s5 (And.intro hf4 he5)))))))))))
    by_cases hs5 : θ5 < pi5 x.filter s5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4
          (Exists.intro s5 (And.intro hf4 hs5))))))))))))
    obtain ⟨k4, hk4⟩ := firstSome_some _ _ _ hf4
    have hg5 : Good5 x e5 θ5 s5 := ⟨try4_legal hk4, not_lt.1 he5, not_lt.1 hs5⟩
    by_cases heT : xT < ET s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s5 (And.intro h5 (And.intro hg5
          (Exists.intro s (And.intro hf5 heT))))))))))))))
    obtain ⟨k5, hk5⟩ := firstSome_some _ _ _ hf5
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Exists.intro s (And.intro hr (And.intro ⟨try5_legal hk5, not_lt.1 heT⟩ ?_)))))))))))))
    have hk' : firstSome _ (fun k => tryT x.filter s ((p.2 i6).2.2 k)) = none :=
      (C1Spec.kept_all x g p.1 6 s _ (show ¬ (6 : ℕ) ≤ 3 by norm_num)).symm.trans hk
    exact fun k => tryT_none (firstSome_none _ _ hk' k)

/-! ### Each row bound on the phase -/

theorem X0_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Row0 ρ) : uPr C1Spec.Phase (X0 x g) ≤ ρ :=
  C1Spec.lift_one x g i0 _ _ hρ fun _ s _ =>
    uPr_comp_le (C1Spec.bal_att0 0) (fun _ hw => hw) (h x.unrank0 s)

theorem X1_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Row1 ρ) : uPr C1Spec.Phase (X1 x g) ≤ ρ :=
  C1Spec.lift_one x g i1 _ _ hρ fun _ s _ =>
    uPr_comp_le (C1Spec.bal_att0 1) (fun _ hw => hw) (h s)

theorem X2_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Row2 ρ) : uPr C1Spec.Phase (X2 x g) ≤ ρ :=
  C1Spec.lift_one x g i2 _ _ hρ fun _ s _ =>
    uPr_comp_le (C1Spec.bal_att0 2) (fun _ hw => hw) (h s)

theorem X3_le {π : ℝ} (hπ : 0 ≤ π) (h : Row3 π) : uPr C1Spec.Phase (X3 x g) ≤ π :=
  C1Spec.lift_two x g i2 i3 (by decide) _ _ hπ fun f s _ =>
    uPr_comp_le
      (Bal.prodMap
        ((bal_equiv ((sh2 x g f s).prodCongr (Equiv.refl (At 2)))).comp (C1Spec.bal_phi_att0 2))
        (C1Spec.bal_att0 3))
      (fun _ hw => hw) (h x.binLay3 s)

theorem XE4_le (e4 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row4in e4 τ) :
    uPr C1Spec.Phase (XE4 x g e4) ≤ τ :=
  C1Spec.lift_two x g i2 i3 (by decide) _ _ hτ fun f s _ =>
    uPr_comp_le
      ((bal_equiv (Equiv.prodShear ((sh2 x g f s).prodCongr (Equiv.refl (At 2)))
          fun u : Ph 2 × At 2 =>
            (sh3 x g f (mkWit (y2 s u.2) (sh2 x g f s u.1))).prodCongr (Equiv.refl (At 3)))).comp
        (Bal.prodMap (C1Spec.bal_phi_att0 2) (C1Spec.bal_phi_att0 3)))
      (fun _ hw => hw) (h x.binLay3 x.binLay4 s)

theorem XX4_le (e4 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row4ex e4 τ) :
    uPr C1Spec.Phase (XX4 x g e4) ≤ τ :=
  C1Spec.lift_one x g i4 _ _ hτ fun _ s hs =>
    uPr_comp_le (C1Spec.bal_atts 4) (fun _ hw => hw) (h x.filter x.binLay4 s hs.1 hs.2)

theorem XE5E_le (e4 e5 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row5inE e4 e5 τ) :
    uPr C1Spec.Phase (XE5E x g e4 e5) ≤ τ :=
  C1Spec.lift_one x g i4 _ _ hτ fun f s hs =>
    uPr_comp_le
      ((bal_equiv ((sh4 x g f s).prodCongr (Equiv.refl (Fin 4096 → At 4)))).comp
        (C1Spec.bal_phi_atts 4))
      (fun _ hw => hw) (h x.filter x.binLay4 s hs.1 hs.2)

theorem XE5S_le (e4 θ5 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row5inS e4 θ5 τ) :
    uPr C1Spec.Phase (XE5S x g e4 θ5) ≤ τ :=
  C1Spec.lift_one x g i4 _ _ hτ fun f s hs =>
    uPr_comp_le
      ((bal_equiv ((sh4 x g f s).prodCongr (Equiv.refl (Fin 4096 → At 4)))).comp
        (C1Spec.bal_phi_atts 4))
      (fun _ hw => hw) (h x.filter x.binLay4 s hs.1 hs.2)

theorem XX5_le (e5 θ5 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row5ex e5 θ5 τ) :
    uPr C1Spec.Phase (XX5 x g e5 θ5) ≤ τ :=
  C1Spec.lift_one x g i5 _ _ hτ fun _ s hs =>
    uPr_comp_le (C1Spec.bal_atts 5) (fun _ hw => hw) (h x.filter s hs.1 hs.2)

theorem XET_le (e5 θ5 xT : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : RowTin e5 θ5 xT τ) :
    uPr C1Spec.Phase (XET x g e5 θ5 xT) ≤ τ :=
  C1Spec.lift_one x g i5 _ _ hτ fun f s hs =>
    uPr_comp_le
      ((bal_equiv ((sh5 x g f s).prodCongr (Equiv.refl (Fin 4096 → At 5)))).comp
        (C1Spec.bal_phi_atts 5))
      (fun _ hw => hw) (h x.filter s hs.1 hs.2)

theorem XXT_le (xT : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : RowTex xT τ) :
    uPr C1Spec.Phase (XXT x g xT) ≤ τ :=
  C1Spec.lift_one x g i6 _ _ hτ fun _ s hs =>
    uPr_comp_le (C1Spec.bal_atts 6) (fun _ hw => hw) (h x.filter s hs.1 hs.2)

omit x g in
theorem Z_le {δ : ℝ} (h : RowDelta δ) : uPr C1Spec.Phase (fun p => frontZF p.1) ≤ δ :=
  uPr_comp_le (bal_fst (α := C1Spec.Front) (β := C1Spec.Om)) (fun _ hw => hw) h

/-! ### The assembly -/

/-- **The per-chain bound `Pr[R_n | 𝒢] ≤ B` of completeness-v2.md Section 4**, from the twelve
rows of the table of `completeness-final.md` Section 7. The thresholds are free: the rows are
needed for one choice of them. -/
theorem chain_le (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600) (h1 : Row1 0.000000001500)
    (h2 : Row2 0.008561429385) (h3 : Row3 0.119194) (h4i : Row4in e4 0.089525291961)
    (h4x : Row4ex e4 0.000000000001) (h5e : Row5inE e4 e5 0.001466622266)
    (h5s : Row5inS e4 θ5 0.229019266418) (h5x : Row5ex e5 θ5 0.000441711531)
    (hTi : RowTin e5 θ5 xT 0.000000000001) (hTx : RowTex xT 0.000000000001)
    (hδ : RowDelta 0.000000000001) :
    uPr C1Spec.Phase (fun p => C1Spec.chain x g p = .fail) ≤ B := by
  refine (uPr_mono (cover_rows x g e4 e5 θ5 xT)).trans ?_
  refine (uPr_or_bound (X0_le x g (by norm_num) h0)
    (uPr_or_bound (X1_le x g (by norm_num) h1)
    (uPr_or_bound (X2_le x g (by norm_num) h2)
    (uPr_or_bound (X3_le x g (by norm_num) h3)
    (uPr_or_bound (XE4_le x g e4 (by norm_num) h4i)
    (uPr_or_bound (XX4_le x g e4 (by norm_num) h4x)
    (uPr_or_bound (XE5E_le x g e4 e5 (by norm_num) h5e)
    (uPr_or_bound (XE5S_le x g e4 θ5 (by norm_num) h5s)
    (uPr_or_bound (XX5_le x g e5 θ5 (by norm_num) h5x)
    (uPr_or_bound (XET_le x g e5 θ5 xT (by norm_num) hTi)
    (uPr_or_bound (XXT_le x g xT (by norm_num) hTx) (Z_le hδ)))))))))))).trans ?_
  norm_num [B]

omit x g in
theorem sites_target : ∀ h : Fin 7, ∀ t ∈ sites h.val, 1 ≤ t.1 ∧ t.1 ≤ 57 := by decide

omit x g in
theorem foldTarget_range : ∀ h : Fin 7, 1 ≤ foldTarget h.val ∧ foldTarget h.val ≤ 57 := by
  decide

omit x g in
/-- The 498 once-only searches of a phase. -/
theorem frontPow_le {e : ℝ} (h : RowPow e) : uPr Front frontPow ≤ 498 * e := by
  unfold frontPow
  refine (uPr_exists_le _).trans ?_
  have h1 : ∀ hh : Fin 7, uPr Front (fun f => ∃ i, ¬ searchOK _ (f hh i).1)
      ≤ ((sites hh.val).length : ℝ) * e := by
    intro hh
    refine (uPr_exists_le _).trans ?_
    have h2 : ∀ i : Fin (sites hh.val).length,
        uPr Front (fun f => ¬ searchOK _ (f hh i).1) ≤ e := by
      intro i
      have ht := sites_target hh _ (List.getElem_mem i.2)
      exact uPr_comp_le (A := fun a => ¬ searchOK _ a)
        ((bal_fst (α := Search ((sites hh.val)[i.val]).1)
            (β := PoolAns ((sites hh.val)[i.val]).2)).comp
          ((bal_eval (W := fun i : Fin (sites hh.val).length =>
              Search ((sites hh.val)[i.val]).1 × PoolAns ((sites hh.val)[i.val]).2) i).comp
            (bal_eval (W := fun h : Fin 7 => (i : Fin (sites h.val).length) →
              Search ((sites h.val)[i.val]).1 × PoolAns ((sites h.val)[i.val]).2) hh)))
        (fun _ hw => hw) (h _ ht.1 ht.2)
    calc ∑ i, _ ≤ ∑ _i : Fin (sites hh.val).length, e := sum_le_sum fun i _ => h2 i
      _ = _ := by simp
  calc ∑ hh, _ ≤ ∑ hh : Fin 7, ((sites hh.val).length : ℝ) * e := sum_le_sum fun hh _ => h1 hh
    _ = 498 * e := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast sites_total

omit x g in
/-- The `1 + 6·4,096 + 498 = 25,075` searches of a phase (Section 6.4). -/
theorem powAny_le {e : ℝ} (h : RowPow e) : uPr C1Spec.Phase C1Spec.powAny ≤ 25075 * e := by
  have hK : ∑ hh : Fin 7, ((C1Spec.Kx hh.val + 1 : ℕ) : ℝ) = 24577 := by
    have h0 : ∑ hh : Fin 7, (C1Spec.Kx hh.val + 1) = 24577 := by decide
    exact_mod_cast h0
  have h1 := C1Spec.powAny_le (frontPow_le h)
    (fun hh => h _ (foldTarget_range hh).1 (foldTarget_range hh).2)
  refine h1.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, hK]
  ring

omit g in
/-- P_256 aborts with probability at most `B^256 + ε_pow` on the uniform law of
`Pre × (Fin 256 → Phase)`. -/
theorem abort_le_of_rows (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600) (h1 : Row1 0.000000001500)
    (h2 : Row2 0.008561429385) (h3 : Row3 0.119194) (h4i : Row4in e4 0.089525291961)
    (h4x : Row4ex e4 0.000000000001) (h5e : Row5inE e4 e5 0.001466622266)
    (h5s : Row5inS e4 θ5 0.229019266418) (h5x : Row5ex e5 θ5 0.000441711531)
    (hTi : RowTin e5 θ5 xT 0.000000000001) (hTx : RowTex xT 0.000000000001)
    (hδ : RowDelta 0.000000000001)
    (hp : RowPow (Real.exp (-128))) :
    uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Spec.run x ω.1 256 ω.2 = none)
      ≤ B ^ 256 + epsPow := by
  have h := C1Spec.abort_le x 256
    (fun g => chain_le x g e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx hδ) (powAny_le hp)
  have he : ((256 : ℕ) : ℝ) * (25075 * Real.exp (-128)) = epsPow := by
    unfold epsPow
    push_cast
    ring
  rw [← he]
  exact h

omit x g in
/-- **Assembly, model M\*.** The twelve row bounds of Section 7 (slices 5 to 12), the δ row and
the per-search proof-of-work bound (slice 14) give `AbortBoundIdeal C1Ideal`. -/
theorem abortBoundIdeal_of_rows (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600) (h1 : Row1 0.000000001500)
    (h2 : Row2 0.008561429385) (h3 : Row3 0.119194) (h4i : Row4in e4 0.089525291961)
    (h4x : Row4ex e4 0.000000000001) (h5e : Row5inE e4 e5 0.001466622266)
    (h5s : Row5inS e4 θ5 0.229019266418) (h5x : Row5ex e5 θ5 0.000441711531)
    (hTi : RowTin e5 θ5 xT 0.000000000001) (hTx : RowTex xT 0.000000000001)
    (hδ : RowDelta 0.000000000001)
    (hp : RowPow (Real.exp (-128))) : AbortBoundIdeal C1Ideal := by
  intro x _
  exact (uniformPr_eq_uPr _).trans_le
    (abort_le_of_rows x e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx hδ hp)

end C1

/-- **Assembly, model M (Theorem 8.1).** For a model with derived offsets over an ideal model
that satisfies the ideal bound, the one-sided transfer of `completeness-final.md` Lemma 1.1
(`hT`, slice 13) gives `AbortBound`. -/
theorem abortBound_of_transfer (M : DerivedChainModel) (hI : AbortBoundIdeal M.toFoldChainModel)
    (hT : ∀ x : M.Request,
      uPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
          (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none)
        ≤ uPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none)
          + epsSamp + epsColl) :
    AbortBound M := by
  intro x _
  have h1 := hI x
  rw [uniformPr_eq_uPr] at h1
  refine (uniformPr_eq_uPr _).trans_le ?_
  linarith [hT x]

/-- **Row bounds imply `AbortBound`** for every model with derived offsets whose ideal part is
`C1Ideal`, given the transfer of Lemma 1.1. -/
theorem C1.abortBound_of_rows (M : DerivedChainModel) (hM : M.toFoldChainModel = C1Ideal)
    (hT : ∀ x : M.Request,
      uPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
          (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none)
        ≤ uPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none)
          + epsSamp + epsColl)
    (e4 e5 θ5 xT : ℝ) (h0 : C1.Row0 0.003279282600) (h1 : C1.Row1 0.000000001500)
    (h2 : C1.Row2 0.008561429385) (h3 : C1.Row3 0.119194) (h4i : C1.Row4in e4 0.089525291961)
    (h4x : C1.Row4ex e4 0.000000000001) (h5e : C1.Row5inE e4 e5 0.001466622266)
    (h5s : C1.Row5inS e4 θ5 0.229019266418) (h5x : C1.Row5ex e5 θ5 0.000441711531)
    (hTi : C1.RowTin e5 θ5 xT 0.000000000001) (hTx : C1.RowTex xT 0.000000000001)
    (hδ : C1.RowDelta 0.000000000001)
    (hp : C1.RowPow (Real.exp (-128))) : AbortBound M :=
  abortBound_of_transfer M
    (hM ▸ C1.abortBoundIdeal_of_rows e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx hδ hp) hT

end AkitaOffset

end

#print axioms AkitaOffset.Spec.inclusion
#print axioms AkitaOffset.Spec.cover
#print axioms AkitaOffset.Spec.all_fail_le
#print axioms AkitaOffset.Spec.abort_le
#print axioms AkitaOffset.C1.overlap_392
#print axioms AkitaOffset.C1.cover_rows
#print axioms AkitaOffset.C1.chain_le
#print axioms AkitaOffset.C1.powAny_le
#print axioms AkitaOffset.C1.abortBoundIdeal_of_rows
#print axioms AkitaOffset.abortBound_of_transfer
#print axioms AkitaOffset.C1.abortBound_of_rows
