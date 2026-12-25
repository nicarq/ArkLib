namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## 2. One L4 attempt: the cap by Markov, and the admission probability -/

/-- **Pool and cap by Markov** (completeness.md Section 2.3; the proof of `admT_prob` of
`Terminal.lean` for any level). For a filter with the sampling law `PoolLaw F I W n g` on a
nonempty isotropic set `I`, cells `c` of physical energy at most `x` and a cap `cap > 0`: the
pool gives `W` masks of `I` whose fold `z` has `‖z‖² ≤ cap` with probability at least
`g (1 − 31 x / cap)`. -/
theorem pool_cap_prob {g : ℝ} {F : Filter} {I : Finset (Fin 128 → ℤ)} (hne : I.Nonempty)
    (hI : Isotropic I) {W n : ℕ} (hlaw : PoolLaw F I W n g) (hg : 0 ≤ g) (P : ℕ)
    (c : ℕ → Fin 128 → ℤ) {cap : ℤ} (hcap : 0 < cap) {x : ℝ} (hE : energy (W * P) c ≤ x) :
    g * (1 - 31 * x / cap) ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ normSq (foldZ (P := P) m c) ≤ cap) := by
  have hlaw' := hlaw (fun m => normSq (foldZ (P := P) m c) ≤ cap)
  have hcapR : (0 : ℝ) < cap := by exact_mod_cast hcap
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ W := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hsum := iso_normSq hI hne W P c
  have hEn : energy (W * P) c = ((∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j : ℤ) : ℝ) :=
    energy_rows W P c
  set En : ℤ := ∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j with hEnd
  set Pi := Fintype.piFinset fun _ : Fin W => I with hPi
  have hcardPi : (#Pi : ℝ) = (#I : ℝ) ^ W := by
    rw [hPi, Fintype.card_piFinset]
    simp
  have hbad : cap * (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℤ)
      ≤ (#I : ℤ) ^ W * (31 * En) := by
    rw [← hsum]
    calc cap * (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℤ)
        = ∑ m ∈ Pi.filter (fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap), cap := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi.filter (fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap),
            normSq (foldZ (P := P) m c) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi, normSq (foldZ (P := P) m c) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi.filter fun m => normSq (foldZ (P := P) m c) ≤ cap) : ℝ)
      + #(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) = (#I : ℝ) ^ W := by
    rw [← hcardPi]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (cap : ℝ) * #(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap)
      ≤ (#I : ℝ) ^ W * (31 * x) := by
    have h1 : ((cap * (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℤ) : ℤ) : ℝ)
        ≤ (((#I : ℤ) ^ W * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ W * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ W * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ W * (1 - 31 * x / cap)
      ≤ #(Pi.filter fun m => normSq (foldZ (P := P) m c) ≤ cap) := by
    have e : (#I : ℝ) ^ W * (1 - 31 * x / cap)
        = (#I : ℝ) ^ W - (#I : ℝ) ^ W * (31 * x) / cap := by ring
    rw [e]
    have h3 : (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℝ)
        ≤ (#I : ℝ) ^ W * (31 * x) / cap := by
      rw [le_div_iff₀ hcapR]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ W * (g * (1 - 31 * x / cap))
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
        m ∈ Pi ∧ normSq (foldZ (P := P) m c) ≤ cap) := by
    calc (#I : ℝ) ^ W * (g * (1 - 31 * x / cap))
        = g * ((#I : ℝ) ^ W * (1 - 31 * x / cap)) := by ring
      _ ≤ g * #(Pi.filter fun m => normSq (foldZ (P := P) m c) ≤ cap) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
            m ∈ Pi ∧ normSq (foldZ (P := P) m c) ≤ cap) := by
          convert hlaw'
  exact le_of_mul_le_mul_left h4 hI0

/-- An event on the first component has the same probability on the product. -/
theorem uPr_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (A : α → Prop) :
    uPr (α × β) (fun a => A a.1) = uPr α A :=
  (bal_fst (α := α) (β := β)).uPr A

/-- **Pool and cap at L4** (completeness-v2.md Section 7.2, first term): for the exact filter and
every `S_4` with `E(S_4) ≤ x`, one attempt has the pool give eight masks with
`‖z_4‖² ≤ cap_L4 = 776,026,197` with probability at least `(1 − 2^-79)(1 − 31 x / cap_L4)`. -/
theorem cap4_prob (bl : BinLay) (s : St 4) {x : ℝ} (hE : E4 bl s ≤ x) :
    (1 - 1 / 2 ^ 79) * (1 - 31 * x / 776026197) ≤
      uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
        normSq (z4 bl s m) ≤ 776026197) := by
  obtain ⟨I, -, hne, hI, hlaw⟩ := maskLawExact_L4
  have h := pool_cap_prob hne hI hlaw (by norm_num) 256 (cells lay4 bl s) (cap := 776026197)
    (by norm_num) (x := x) hE
  have hc : ((776026197 : ℤ) : ℝ) = 776026197 := by norm_num
  rw [hc] at h
  refine h.trans ?_
  have h2 := uPr_fst (β := Fin 256 → Fin 128 → Fin 64)
    (fun a : Fin 172 → Fin (2 ^ 130) => ∃ m, poolMasks outerFilter 8 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 8 => I) ∧
      normSq (foldZ (P := 256) m (cells lay4 bl s)) ≤ 776026197)
  rw [← h2]
  exact uPr_mono fun a ⟨m, hm, _, hcap⟩ => ⟨m, hm, hcap⟩

/-- An attempt that passes the pool and the cap is admitted or leaves the range; the second
event is charged `ε(E(S_4))`. -/
theorem adm4_ge (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
        normSq (z4 bl s m) ≤ 776026197) - eps (E4 bl s)
      ≤ uPr (At 4) (adm4 outerFilter bl s) := by
  have h := uPr_le_add_of_imp (α := At 4)
    (A := fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (B := adm4 outerFilter bl s)
    (C := fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)))
    (fun a ⟨m, hm, hcap⟩ => by
      by_cases hr : InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))
      · exact Or.inl ⟨m, hm, hcap, hr⟩
      · exact Or.inr ⟨m, hm, hr⟩)
  have h2 := encoding_charge_exact bl s hs
  linarith

/-- **The admission probability of one L4 attempt** (completeness-v2.md Section 7.2): for the
exact filter and a legal `S_4` with `E(S_4) ≤ e4`, one attempt is admitted with probability at
least `a_4 − ε(e4)`, with `a_4 = g_8 (1 − 31 e4 / cap_L4)` and `g_8 = 1 − 2^-79`. -/
theorem adm4_prob (bl : BinLay) (s : St 4) (hs : Legal4 s) {e4 : ℝ} (hE : E4 bl s ≤ e4) :
    (1 - 1 / 2 ^ 79) * (1 - 31 * e4 / 776026197) - eps e4
      ≤ uPr (At 4) (adm4 outerFilter bl s) := by
  have h1 := cap4_prob bl s hE
  have h2 := adm4_ge bl s hs
  have h3 := eps_mono hE
  linarith

/-- The constant `a_4` at `E*_4 = 24,558,997.5` with `g_8 = 1 − 2^-79`: at least `0.01893914`. -/
theorem a4_star :
    (0.01893914 : ℝ) ≤ (1 - 1 / 2 ^ 79) * (1 - 31 * (49117995 / 2) / 776026197) := by
  norm_num

/-- At `E*_4 = 24,558,997.5` one L4 attempt is admitted with probability at least
`0.018782 ≤ a_4 − ε(E*_4)`. -/
theorem adm4_prob_star (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (hE : E4 bl s ≤ 49117995 / 2) : 0.018782 ≤ uPr (At 4) (adm4 outerFilter bl s) := by
  have h1 := adm4_prob bl s hs hE
  have h2 := eps_star
  have h3 := a4_star
  linarith

/-! ## 3. The L4 exhaustion row -/

/-- Row `T_4ex` of `Model.lean` for the one filter of the edited protocol: `Row4ex` with
`F = outerFilter` in place of "every `F : Filter`". -/
def Row4exExact (e4 τ : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Fin 4096 → At 4) (fun a => ∀ k, ¬ adm4 outerFilter bl s (a k)) ≤ τ

/-- **Row `T_4ex` for the exact filter** (completeness-v2.md Section 7.2): for every legal `S_4`
with `E(S_4) ≤ e4 ≤ 24,558,997.5`, all 4,096 attempts are rejected with probability at most
`(1 − 0.018782)^4096 ≤ 2·10⁻³⁴`. No hypothesis. -/
theorem row4exExact {e4 : ℝ} (he : e4 ≤ 49117995 / 2) : Row4exExact e4 (2 / 10 ^ 34) := by
  intro bl s hs hE
  have hlow := adm4_prob_star bl s hs (hE.trans he)
  have hp1 := uPr_le_one (adm4 outerFilter bl s)
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith)
    (by linarith : 1 - uPr (At 4) (adm4 outerFilter bl s) ≤ 1 - 0.018782) 4096).trans ?_
  have h1 : ((1 : ℝ) - 0.018782) ^ 16 ≤ 0.73836 := by norm_num
  have h2 : (0.73836 : ℝ) ^ 16 ≤ 0.00781 := by norm_num
  have h3 : (0.00781 : ℝ) ^ 16 ≤ 2 / 10 ^ 34 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.018782) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.018782) ^ 4096 = ((((1 : ℝ) - 0.018782) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.73836 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.00781 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 2 / 10 ^ 34 := h3

/-- Row `T_4ex` for the exact filter at the table value `10⁻¹²` and the threshold
`E*_4 = 24,558,997.5`. -/
theorem row4exExact_table : Row4exExact (49117995 / 2) 0.000000000001 := fun bl s h1 h2 =>
  (row4exExact le_rfl bl s h1 h2).trans (by norm_num)

/-! ## 4. The selection ratio at L4 and the L5 entry energy row -/

/-- `L4Ratio` of `Terminal.lean` for the one filter of the edited protocol (completeness-v2.md
Section 7.3): for every legal `S_4` with `E(S_4) ≤ e4`, one attempt passes the pool and the cap
with probability at most `r4` times the probability that it is admitted. -/
def L4RatioExact (e4 r4 : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      normSq (z4 bl s m) ≤ 776026197) ≤ r4 * uPr (At 4) (adm4 outerFilter bl s)

/-- **The selection ratio at L4 for the exact filter** (completeness-v2.md Section 7.3). With
`x = Pr_1[pool and cap] ≥ a_4` and `p = Pr_1[admitted] ≥ x − ε(E*_4)`: `x ≤ r̄_4 p` with
`r̄_4 = 1.0083621 ≥ a_4 / (a_4 − ε(E*_4))`. Under the exact filter the pool event is the event
`G_4`, so the term `1 − g_8` of the paper's `r̄_4` does not appear. No hypothesis. -/
theorem l4RatioExact {e4 : ℝ} (he : e4 ≤ 49117995 / 2) : L4RatioExact e4 1.0083621 := by
  intro bl s hs hE
  have h1 := cap4_prob bl s (hE.trans he)
  have h2 := adm4_ge bl s hs
  have h3 := (eps_mono (hE.trans he)).trans eps_star
  have h4 := a4_star
  linarith

/-- Row `T_5in`, energy, of `Model.lean` for the one filter of the edited protocol: `Row5inE`
with `F = outerFilter` in place of "every `F : Filter`". -/
def Row5inEExact (e4 e5 τ : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 outerFilter bl s w.1 (w.2 k)) = some s5 ∧
        e5 < E5 s5) ≤ τ

/-- **The field digit law** `FieldLaw64` that `Terminal.lean` takes as a hypothesis, from
`FieldDigits.lean`: `f64` is `FieldDigits.fZ 64 6`. -/
theorem fieldLaw64 : FieldLaw64 :=
  ⟨FieldDigits.sum_fZ_64, FieldDigits.sum_fZ_sq_64, FieldDigits.fZ_le_64⟩

/-- `row5inE` of `Terminal.lean` for the exact filter: the proof of
`terminal/part6_row5.lean` with `outerFilter` for `F`. -/
theorem row5inEExact_of (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4RatioExact e4 r4) (hr0 : 0 ≤ r4)
    {e5 : ℝ} (he5 : mu5 + 572607 ≤ e5) :
    Row5inEExact e4 e5
      (r4 * Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3)))) := by
  intro bl s hs hE
  refine uPr_firstSome_ratio (adm4 outerFilter bl s)
    (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun φ a => try4 outerFilter bl s φ a) (fun s5 => e5 < E5 s5)
    (fun φ a s5 => try4_some_adm outerFilter bl s φ a s5)
    (fun φ a => try4_none_adm outerFilter bl s φ a)
    (fun a ⟨m, hm, hC, _⟩ => ⟨m, hm, hC⟩) 4096 hr0 (Real.exp_pos _).le ?_ (hR bl s hs hE)
  refine uPr_cond_le (P := Fin 172 → Fin (2 ^ 130)) (O := Fin 256 → Fin 128 → Fin 64)
    (Φ := Ph 4)
    (fun pool => ∃ m, poolMasks outerFilter 8 pool = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun pool u => ∃ s5, try4 outerFilter bl s u.2 (pool, u.1) = some s5 ∧ e5 < E5 s5) ?_
  rintro pool ⟨m, hm, hC⟩
  refine uPr_comp_le (bal_equiv (Equiv.prodComm (Fin 256 → Fin 128 → Fin 64) (Ph 4)))
    (A := fun u : Ph 4 × (Fin 256 → Fin 128 → Fin 64) =>
      e5 < E5 (mkWit (fun p k => z4 bl s m p k + (((u.2 p k).val : ℤ) - 32)) u.1))
    ?_ (entry5 hF (z4 bl s m) hC he5)
  rintro p ⟨s5, h, hE5⟩
  obtain ⟨m', hm', -, rfl⟩ := bind_ite_some h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  exact hE5

theorem mu5_star : mu5 + 572607 ≤ 45049062.5 := by
  unfold mu5
  norm_num

/-- **Row `T_5in`, energy, for the exact filter** (completeness-v2.md Section 7.4 with
Lemma 5.3′, ratio form): for `e4 ≤ E*_4 = 24,558,997.5` and `e5 ≥ E*_5 = 45,049,062.5`, the row
holds with `r̄_4 · tail_5 ≤ 1.0083621 · 0.001049355 ≤ 0.0010581299`. No hypothesis. -/
theorem row5inEExact {e4 : ℝ} (he4 : e4 ≤ 49117995 / 2) {e5 : ℝ} (he5 : 45049062.5 ≤ e5) :
    Row5inEExact e4 e5 0.0010581299 := fun bl s h1 h2 =>
  (row5inEExact_of fieldLaw64 (l4RatioExact he4) (by norm_num) (mu5_star.trans he5)
    bl s h1 h2).trans
    ((mul_le_mul_of_nonneg_left Bernstein.tail_5_le (by norm_num)).trans (by norm_num))

/-- Row `T_5in`, energy, for the exact filter at the old table value `0.001466622266` and the
thresholds `E*_4 = 24,558,997.5`, `E*_5 = 45,049,062.5`. -/
theorem row5inEExact_table : Row5inEExact (49117995 / 2) 45049062.5 0.001466622266 :=
  fun bl s h1 h2 => (row5inEExact le_rfl le_rfl bl s h1 h2).trans (by norm_num)

end C1

end AkitaOffset
