noncomputable section

namespace AkitaOffset

/-! ## Balanced maps on dependent products -/

/-- A map that acts on every coordinate by a balanced map is balanced. -/
theorem bal_piMap {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] {g : ∀ i, α i → β i} (h : ∀ i, Bal (g i)) :
    Bal (fun (u : ∀ i, α i) => fun i => g i (u i)) := by
  choose c hc hcard using h
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ => hc i, fun y => ?_⟩
  have h1 : (univ.filter fun u : ∀ i, α i => (fun i => g i (u i)) = y)
      = Fintype.piFinset fun i => univ.filter fun a => g i a = y i := by
    ext u
    simp [funext_iff, Fintype.mem_piFinset]
  have h2 : #(Fintype.piFinset fun i => univ.filter fun a => g i a = y i) = ∏ i, c i := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ => hcard i (y i)
  rw [← h2, ← h1]
  congr!

theorem bal_zip {ι : Type} [Fintype ι] [DecidableEq ι] {α β γ : ι → Type} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)] {f : ∀ i, α i × β i → γ i} (h : ∀ i, Bal (f i)) :
    Bal (fun p : (∀ i, α i) × (∀ i, β i) => fun i => f i (p.1 i, p.2 i)) :=
  (bal_piMap h).comp (bal_equiv (Equiv.arrowProdEquivProdArrow ι α β).symm)

theorem bal_keep {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {f : β × γ → δ} (hf : Bal f) : Bal (fun p : (α × β) × γ => (p.1.1, f (p.1.2, p.2))) :=
  (Bal.prodMap (bal_id (α := α)) hf).comp (bal_equiv (Equiv.prodAssoc α β γ))

theorem bal_pi2 {P Q α β : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype α] [Fintype β] {φ : α → β} (h : Bal φ) :
    Bal (fun (w : P → Q → α) (r : P) (k : Q) => φ (w r k)) :=
  bal_pi (bal_pi h)

/-- Reads of distinct elements of uniform streams, each cut into independent uniform elements,
are independent and uniform. -/
theorem bal_read {C ι Wd Pos B : Type} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    [Fintype Wd] [Fintype Pos] [DecidableEq Pos] [Fintype B] [Nonempty B] (rd : Wd → Pos → B)
    (hrd : Bal rd) (e : ι → C × Pos) (he : Function.Injective e) :
    Bal (fun W : C → Wd => fun i => rd (W (e i).1) (e i).2) :=
  ((bal_comp_inj e he).comp (bal_equiv (Equiv.curry C Pos B).symm)).comp (bal_pi hrd)

/-! ## Lemma 1.1, streams form

`Deriv` has one offset type and one sampler. The response offsets are bytes of a stream and the
`Z_q` offsets are capped samples of 8 words, and a key prefix may read both kinds. `XDeriv` keeps
only what the collision step of Lemma 1.1 uses: the offsets are any function `dec` of the streams
that the run reads. -/

/-- The layout of a derivation whose offsets are a function of the streams. -/
structure XDeriv (A V C Msg Lab Wd : Type) where
  /-- The offsets that the samplers give on the streams. -/
  dec : (C → Wd) → V
  /-- The label `ℓ_s ‖ LE32(j)` of an `H_off` input. -/
  lab : C → Lab
  /-- The order of the keys. -/
  rank : C → ℕ
  depth : ℕ
  w0 : Wd
  /-- The absorbed prefix at the key of an `H_off` input, as a function of the other answers
  and of the offsets. -/
  pre : A → V → C → List Msg

/-- The hypotheses of the collision step of Lemma 1.1 on a layout. -/
structure XDeriv.Valid {A V C Msg Lab Wd : Type} [Fintype C] [DecidableEq Msg]
    (D : XDeriv A V C Msg Lab Wd) (N : ℕ) : Prop where
  rank_lt : ∀ c, D.rank c < D.depth
  /-- A key prefix reads only offsets that are decoded from streams of smaller rank. -/
  pre_past : ∀ a W W' c, (∀ c', D.rank c' < D.rank c → W c' = W' c') →
    D.pre a (D.dec W) c = D.pre a (D.dec W') c
  /-- Distinct `H_off` inputs of the layout have distinct (prefix, label) pairs. -/
  sep : ∀ a v, Function.Injective fun c => (D.pre a v c, D.lab c)
  /-- The digest chains of the key prefixes make at most `N` `H_side` evaluations. -/
  count : ∀ a v, #(prefixClosure (univ.image (D.pre a v))) ≤ N

namespace XDeriv

variable {A V C Msg Lab Dg Wd : Type} (D : XDeriv A V C Msg Lab Wd)

/-- One pass of the derivation: the streams, when the key prefixes read the offsets of `W`. -/
def pass (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) (W : C → Wd) : C → Wd :=
  fun c => Ho (dig Hs (D.pre a (D.dec W) c), D.lab c)

/-- The streams that the derivation reads: the fixed point of `pass` (`words_fix`). -/
def words (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) : C → Wd :=
  (D.pass Hs Ho a)^[D.depth] fun _ => D.w0

/-- The `H_off` input of `c` when the streams read so far are `W`. -/
def key (Hs : Option (Dg × Msg) → Dg) (a : A) (c : C) (W : C → Wd) : Dg × Lab :=
  (dig Hs (D.pre a (D.dec W) c), D.lab c)

/-- The stream of every input is the answer of `H_off` at the side digest of its key prefix, and
that prefix is computed from the offsets of the streams themselves. -/
theorem words_fix [Fintype C] [DecidableEq Msg] {N : ℕ} (hv : D.Valid N)
    (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) :
    D.pass Hs Ho a (D.words Hs Ho a) = D.words Hs Ho a :=
  iterate_fix (D.pass Hs Ho a) D.rank
    (fun W W' c h => by
      simp only [pass]
      rw [hv.pre_past a W W' c h])
    D.depth hv.rank_lt _

/-- For fixed streams, two `H_off` inputs of the layout coincide only if the side digest is not
injective on the key prefixes. -/
theorem bad_le [Fintype C] [Fintype Msg] [DecidableEq Msg] [Fintype Dg] [DecidableEq Dg]
    [Nonempty Dg] {N : ℕ} (hv : D.Valid N) (a : A) (W : C → Wd) :
    uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  have hm : ∀ c, D.pre a (D.dec W) c
      ∈ (prefixClosure (univ.image (D.pre a (D.dec W))) : Set (List Msg)) := fun c =>
    Finset.mem_coe.2 (self_mem_prefixClosure (mem_image_of_mem _ (mem_univ c)))
  have h1 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs)
        (prefixClosure (univ.image (D.pre a (D.dec W))) : Set (List Msg))) :=
    uPr_mono fun Hs hn hinj => hn fun c c' hcc => by
      simp only [key, Prod.mk.injEq] at hcc
      exact hv.sep a (D.dec W) (Prod.ext (hinj (hm c) (hm c') hcc.1) hcc.2)
  have h2 := dig_collision_le (Dg := Dg) (prefixClosure (univ.image (D.pre a (D.dec W))))
    fun π h => dropLast_mem_prefixClosure h
  have h3 : (#(prefixClosure (univ.image (D.pre a (D.dec W)))) : ℝ) ≤ N := by
    exact_mod_cast hv.count a (D.dec W)
  refine h1.trans (h2.trans ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2

/-- **Collision step of Lemma 1.1 (M to M_1), one-sided.** An event of the streams that the
derivation reads has at most its probability on independent uniform streams, one per `H_off`
input of the layout, plus the digest collision bound. -/
theorem transfer [Fintype A] [Nonempty A] [Fintype C] [DecidableEq C] [Fintype Msg]
    [DecidableEq Msg] [Fintype Lab] [DecidableEq Lab] [Fintype Dg] [DecidableEq Dg] [Nonempty Dg]
    [Fintype Wd] [Nonempty Wd] {N : ℕ} (hv : D.Valid N) (X : A × (C → Wd) → Prop) :
    uPr (A × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => X (ω.1, D.words ω.2.1 ω.2.2 ω.1))
      ≤ uPr (A × (C → Wd)) X + (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  let R : A × (Option (Dg × Msg) → Dg) → (Dg × Lab → Wd) → (C → Wd) :=
    fun p Ho => D.words p.2 Ho p.1
  let G : A × (Option (Dg × Msg) → Dg) → (C → Wd) → Prop :=
    fun p W => Function.Injective fun c => D.key p.2 p.1 c W
  have hA := uPr_param_le_good R G (fun p W hW => by
    have hR : ∀ (Ho : Dg × Lab → Wd) c, R p Ho c = Ho (D.key p.2 p.1 c (R p Ho)) := by
      intro Ho c
      exact (congrFun (D.words_fix hv p.2 Ho p.1) c).symm
    have hk : ∀ c (W W' : C → Wd), (∀ c', D.rank c' < D.rank c → W c' = W' c') →
        D.key p.2 p.1 c W = D.key p.2 p.1 c W' := by
      intro c W W' h
      simp only [key]
      rw [hv.pre_past p.1 W W' c h]
    convert fibre_adaptive (R p) (fun c W => D.key p.2 p.1 c W) D.rank hR hk W hW)
    (fun y => X (y.1.1, y.2))
  have hL : uPr (A × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => X (ω.1, D.words ω.2.1 ω.2.2 ω.1))
      = uPr ((A × (Option (Dg × Msg) → Dg)) × (Dg × Lab → Wd))
        (fun x => X (x.1.1, R x.1 x.2)) :=
    ((bal_equiv (Equiv.prodAssoc A (Option (Dg × Msg) → Dg) (Dg × Lab → Wd))).uPr
      (fun ω => X (ω.1, D.words ω.2.1 ω.2.2 ω.1))).symm
  have hI : uPr ((A × (Option (Dg × Msg) → Dg)) × (C → Wd)) (fun y => X (y.1.1, y.2))
      = uPr (A × (C → Wd)) X :=
    (Bal.prodMap (bal_fst (α := A) (β := Option (Dg × Msg) → Dg)) (bal_id (α := C → Wd))).uPr X
  have hB : uPr ((A × (Option (Dg × Msg) → Dg)) × (C → Wd))
      (fun y => ¬ G y.1 y.2) ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
    let σ : (A × (C → Wd)) × (Option (Dg × Msg) → Dg)
        ≃ (A × (Option (Dg × Msg) → Dg)) × (C → Wd) :=
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl,
        fun _ => rfl⟩
    rw [← (bal_equiv σ).uPr (fun y => ¬ G y.1 y.2)]
    exact uPr_prod_le (A := fun x : (A × (C → Wd)) × (Option (Dg × Msg) → Dg) =>
      ¬ G (σ x).1 (σ x).2) fun aw => D.bad_le hv aw.1 aw.2
  rw [hL]
  linarith

end XDeriv

