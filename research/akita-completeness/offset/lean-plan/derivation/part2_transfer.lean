/-! ## Lemma 1.1, abstract form

`A` holds the oracle answers that are not `Z_q` offsets, and `ι` indexes the offsets, so the
ideal model M\* is the uniform law on `A × (ι → Z)`. In the derived model M the offsets are
computed from a side digest table `Hs` and an offset table `Ho`:

* `C` indexes the `H_off` inputs that the run can read (one per key, site and chunk);
* `Ho (d, ℓ)` is the stream at digest `d` and label `ℓ`, and `blocks` cuts a stream into the
  blocks that its elements read;
* the offset `i` is element `pos i` of the stream of input `ch i`, whose key is the side
  digest of the absorbed prefix `pre a v (ch i)`. The prefix may read the offsets `v` of
  smaller rank. -/

/-- The layout of an offset derivation. -/
structure Deriv (A ι C Z Msg Lab Wd Pos Blk : Type) where
  /-- The blocks of words that the elements of a stream read. -/
  blocks : Wd → Pos → Blk
  /-- The capped sampler on one block. -/
  capB : Blk → Z
  /-- The sampler on one block without the cap: `none` when the cap is reached. -/
  sampB : Blk → Option Z
  /-- The `H_off` input that serves offset `i`. -/
  ch : ι → C
  /-- The position of offset `i` in its stream. -/
  pos : ι → Pos
  /-- The label `ℓ_s ‖ LE32(j)` of an `H_off` input. -/
  lab : C → Lab
  /-- The order of the keys. -/
  rank : C → ℕ
  depth : ℕ
  z0 : Z
  /-- The absorbed prefix at the key of an `H_off` input, as a function of the other answers
  and of the offsets. -/
  pre : A → (ι → Z) → C → List Msg

/-- The hypotheses of Lemma 1.1 on a layout. -/
structure Deriv.Valid {A ι C Z Msg Lab Wd Pos Blk : Type} [Fintype ι] [Fintype C] [Fintype Z]
    [Fintype Wd] [Fintype Pos] [DecidableEq Pos] [Fintype Blk] [DecidableEq Msg]
    (D : Deriv A ι C Z Msg Lab Wd Pos Blk) (ρ : ℝ) (N : ℕ) : Prop where
  /-- A uniform stream gives independent uniform blocks. -/
  blocks_bal : Bal D.blocks
  cap_of_samp : ∀ b z, D.sampB b = some z → D.capB b = z
  /-- The uncapped sampler, completed by a uniform fallback value, is uniform. -/
  samp_bal : Bal (fun p : Z × Blk => (D.sampB p.2).getD p.1)
  /-- A block reaches the cap with probability at most `ρ`. -/
  samp_none : uPr Blk (fun b => D.sampB b = none) ≤ ρ
  /-- Distinct offsets read distinct elements. -/
  addr_inj : Function.Injective fun i => (D.ch i, D.pos i)
  rank_lt : ∀ c, D.rank c < D.depth
  /-- A key prefix reads only offsets of smaller rank. -/
  pre_past : ∀ a v v' c, (∀ i, D.rank (D.ch i) < D.rank c → v i = v' i) →
    D.pre a v c = D.pre a v' c
  /-- Distinct `H_off` inputs of the layout have distinct (prefix, label) pairs: the indexing
  of M\* by (prefix, site, coordinate). -/
  sep : ∀ a v, Function.Injective fun c => (D.pre a v c, D.lab c)
  /-- The digest chains of the key prefixes make at most `N` `H_side` evaluations. -/
  count : ∀ a v, #(prefixClosure (univ.image (D.pre a v))) ≤ N

namespace Deriv

variable {A ι C Z Msg Lab Dg Wd Pos Blk : Type} (D : Deriv A ι C Z Msg Lab Wd Pos Blk)

/-- One pass of the derivation: the offsets, when the key prefixes read the offsets `v`. -/
def pass (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) (v : ι → Z) : ι → Z :=
  fun i => D.capB (D.blocks (Ho (dig Hs (D.pre a v (D.ch i)), D.lab (D.ch i))) (D.pos i))

/-- The derived offsets: the fixed point of `pass` (`derive_fix`). -/
def derive (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) : ι → Z :=
  (D.pass Hs Ho a)^[D.depth] fun _ => D.z0

/-- The offsets that the capped sampler gives on the streams `W`. -/
def capvec (W : C → Wd) : ι → Z := fun i => D.capB (D.blocks (W (D.ch i)) (D.pos i))

/-- The streams that the derivation reads. -/
def words (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) : C → Wd :=
  fun c => Ho (dig Hs (D.pre a (D.derive Hs Ho a) c), D.lab c)

/-- The `H_off` input of `c` when the streams read so far are `W`. -/
def key (Hs : Option (Dg × Msg) → Dg) (a : A) (c : C) (W : C → Wd) : Dg × Lab :=
  (dig Hs (D.pre a (D.capvec W) c), D.lab c)

variable [Fintype A] [Nonempty A] [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  [Fintype Z] [Nonempty Z] [Fintype Msg] [DecidableEq Msg] [Fintype Lab] [DecidableEq Lab]
  [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] [Fintype Wd] [Nonempty Wd] [Fintype Pos]
  [DecidableEq Pos] [Fintype Blk] [Nonempty Blk] {ρ : ℝ} {N : ℕ}

omit [Fintype A] [Nonempty A] [DecidableEq ι] [DecidableEq C] [Nonempty Z] [Fintype Msg]
  [Fintype Lab] [DecidableEq Lab] [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] [Nonempty Wd]
  [Nonempty Blk] in
/-- The derived offsets satisfy the derivation: offset `i` is the capped sample of its element
of the stream at the side digest of its key prefix, and that prefix is computed from the derived
offsets themselves. -/
theorem derive_fix (hv : D.Valid ρ N) (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd)
    (a : A) : D.pass Hs Ho a (D.derive Hs Ho a) = D.derive Hs Ho a :=
  iterate_fix (D.pass Hs Ho a) (fun i => D.rank (D.ch i))
    (fun v v' i h => by
      simp only [pass]
      rw [hv.pre_past a v v' (D.ch i) h])
    D.depth (fun _ => hv.rank_lt _) _

omit [Fintype A] [Nonempty A] [DecidableEq ι] [DecidableEq C] [Nonempty Z] [Fintype Msg]
  [Fintype Lab] [DecidableEq Lab] [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] [Nonempty Wd]
  [Nonempty Blk] in
theorem derive_eq_capvec (hv : D.Valid ρ N) (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd)
    (a : A) : D.derive Hs Ho a = D.capvec (D.words Hs Ho a) :=
  (D.derive_fix hv Hs Ho a).symm

omit [Fintype A] [Nonempty A] [DecidableEq ι] [DecidableEq C] [Nonempty Z] [Fintype Lab]
  [DecidableEq Lab] [Nonempty Wd] [Nonempty Blk] in
/-- **Step 1 of Lemma 1.1.** For fixed streams, two `H_off` inputs of the layout coincide only
if the side digest is not injective on the key prefixes. -/
theorem bad_le (hv : D.Valid ρ N) (a : A) (W : C → Wd) :
    uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  have hm : ∀ c, D.pre a (D.capvec W) c
      ∈ (prefixClosure (univ.image (D.pre a (D.capvec W))) : Set (List Msg)) := fun c =>
    Finset.mem_coe.2 (self_mem_prefixClosure (mem_image_of_mem _ (mem_univ c)))
  have h1 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs)
        (prefixClosure (univ.image (D.pre a (D.capvec W))) : Set (List Msg))) :=
    uPr_mono fun Hs hn hinj => hn fun c c' hcc => by
      simp only [key, Prod.mk.injEq] at hcc
      exact hv.sep a (D.capvec W) (Prod.ext (hinj (hm c) (hm c') hcc.1) hcc.2)
  have h2 := dig_collision_le (Dg := Dg) (prefixClosure (univ.image (D.pre a (D.capvec W))))
    fun π h => dropLast_mem_prefixClosure h
  have h3 : (#(prefixClosure (univ.image (D.pre a (D.capvec W)))) : ℝ) ≤ N := by
    exact_mod_cast hv.count a (D.capvec W)
  refine h1.trans (h2.trans ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2

omit [Fintype Msg] [Fintype Lab] [DecidableEq Lab] in
/-- **Step 2 of Lemma 1.1.** On uniform streams the capped offsets are uniform up to the event
that some block reaches the cap. -/
theorem ideal_le (hv : D.Valid ρ N) (Ab : A × (ι → Z) → Prop) (S : Type) [Fintype S]
    [Nonempty S] :
    uPr (((A × (ι → Z)) × S) × (C → Wd)) (fun y => Ab (y.1.1.1, D.capvec y.2))
      ≤ uPr (A × (ι → Z)) Ab + Fintype.card ι * ρ := by
  have hβ : Bal (fun W : C → Wd => fun i => D.blocks (W (D.ch i)) (D.pos i)) :=
    ((bal_comp_inj (fun i => (D.ch i, D.pos i)) hv.addr_inj).comp
      (bal_equiv (Equiv.curry C Pos Blk).symm)).comp (bal_pi hv.blocks_bal)
  have hψ : Bal (fun p : (ι → Z) × (ι → Blk) => fun i => (D.sampB (p.2 i)).getD (p.1 i)) :=
    (bal_pi hv.samp_bal).comp
      (bal_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Z) (fun _ => Blk)).symm)
  let Φ : ((A × (ι → Z)) × S) × (C → Wd) → A × (ι → Z) := fun y =>
    (y.1.1.1, fun i => (D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i))).getD (y.1.1.2 i))
  have hΦ : Bal Φ :=
    ((Bal.prodMap (bal_id (α := A)) hψ).comp
      (bal_equiv (Equiv.prodAssoc A (ι → Z) (ι → Blk)))).comp
      (Bal.prodMap (bal_fst (α := A × (ι → Z)) (β := S)) hβ)
  have himp : ∀ y : ((A × (ι → Z)) × S) × (C → Wd), Ab (y.1.1.1, D.capvec y.2) →
      Ab (Φ y) ∨ ∃ i, D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none := by
    intro y hy
    by_cases h : ∃ i, D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none
    · exact Or.inr h
    · refine Or.inl ?_
      have he : D.capvec y.2
          = fun i => (D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i))).getD (y.1.1.2 i) := by
        funext i
        cases hs : D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) with
        | none => exact absurd ⟨i, hs⟩ h
        | some z => exact hv.cap_of_samp _ z hs
      rw [he] at hy
      exact hy
  have h1 : ∀ i, uPr (((A × (ι → Z)) × S) × (C → Wd))
      (fun y => D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none) ≤ ρ := by
    intro i
    refine le_of_eq_of_le (((bal_eval (W := fun _ : Pos => Blk) (D.pos i)).comp
      (hv.blocks_bal.comp ((bal_eval (W := fun _ : C => Wd) (D.ch i)).comp
        (bal_snd (α := (A × (ι → Z)) × S) (β := C → Wd))))).uPr
          (fun b => D.sampB b = none)) hv.samp_none
  calc uPr (((A × (ι → Z)) × S) × (C → Wd)) (fun y => Ab (y.1.1.1, D.capvec y.2))
      ≤ uPr (((A × (ι → Z)) × S) × (C → Wd)) (fun y => Ab (Φ y))
        + uPr (((A × (ι → Z)) × S) × (C → Wd))
          (fun y => ∃ i, D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none) :=
        uPr_le_add_of_imp himp
    _ ≤ uPr (A × (ι → Z)) Ab + ∑ _i : ι, ρ :=
        add_le_add (hΦ.uPr Ab).le ((uPr_exists_le _).trans (sum_le_sum fun i _ => h1 i))
    _ = uPr (A × (ι → Z)) Ab + Fintype.card ι * ρ := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- **`completeness-final.md` Lemma 1.1, one-sided, abstract form.** The probability of an
event of the run with derived offsets is at most its probability with ideal offsets, plus the
number of offsets times the cap probability, plus the digest collision bound. -/
theorem transfer (hv : D.Valid ρ N) (Ab : A × (ι → Z) → Prop) :
    uPr ((A × (ι → Z)) × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => Ab (ω.1.1, D.derive ω.2.1 ω.2.2 ω.1.1))
      ≤ uPr (A × (ι → Z)) Ab + Fintype.card ι * ρ + (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  let R : (A × (ι → Z)) × (Option (Dg × Msg) → Dg) → (Dg × Lab → Wd) → (C → Wd) :=
    fun p Ho => D.words p.2 Ho p.1.1
  let G : (A × (ι → Z)) × (Option (Dg × Msg) → Dg) → (C → Wd) → Prop :=
    fun p W => Function.Injective fun c => D.key p.2 p.1.1 c W
  have hA := uPr_param_le_good R G (fun p W hW => by
    have hR : ∀ (Ho : Dg × Lab → Wd) c, R p Ho c = Ho (D.key p.2 p.1.1 c (R p Ho)) := by
      intro Ho c
      show Ho (dig p.2 (D.pre p.1.1 (D.derive p.2 Ho p.1.1) c), D.lab c)
        = Ho (dig p.2 (D.pre p.1.1 (D.capvec (D.words p.2 Ho p.1.1)) c), D.lab c)
      rw [← D.derive_eq_capvec hv]
    have hk : ∀ c (W W' : C → Wd), (∀ c', D.rank c' < D.rank c → W c' = W' c') →
        D.key p.2 p.1.1 c W = D.key p.2 p.1.1 c W' := by
      intro c W W' h
      simp only [key]
      rw [hv.pre_past p.1.1 (D.capvec W) (D.capvec W') c fun i hi => by
        simp only [capvec]
        rw [h (D.ch i) hi]]
    convert fibre_adaptive (R p) (fun c W => D.key p.2 p.1.1 c W) D.rank hR hk W hW)
    (fun y => Ab (y.1.1.1, D.capvec y.2))
  have hL : uPr ((A × (ι → Z)) × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => Ab (ω.1.1, D.derive ω.2.1 ω.2.2 ω.1.1))
      = uPr (((A × (ι → Z)) × (Option (Dg × Msg) → Dg)) × (Dg × Lab → Wd))
        (fun x => Ab (x.1.1.1, D.capvec (R x.1 x.2))) := by
    rw [← (bal_equiv (Equiv.prodAssoc (A × (ι → Z)) (Option (Dg × Msg) → Dg)
      (Dg × Lab → Wd))).uPr (fun ω => Ab (ω.1.1, D.derive ω.2.1 ω.2.2 ω.1.1))]
    refine uPr_congr fun x => ?_
    show Ab (x.1.1.1, D.derive x.1.2 x.2 x.1.1.1) ↔ _
    rw [D.derive_eq_capvec hv]
  have hB : uPr (((A × (ι → Z)) × (Option (Dg × Msg) → Dg)) × (C → Wd))
      (fun y => ¬ G y.1 y.2) ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
    let σ : ((A × (ι → Z)) × (C → Wd)) × (Option (Dg × Msg) → Dg)
        ≃ ((A × (ι → Z)) × (Option (Dg × Msg) → Dg)) × (C → Wd) :=
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl,
        fun _ => rfl⟩
    rw [← (bal_equiv σ).uPr (fun y => ¬ G y.1 y.2)]
    exact uPr_prod_le (A := fun x : ((A × (ι → Z)) × (C → Wd)) × (Option (Dg × Msg) → Dg) =>
      ¬ G (σ x).1 (σ x).2) fun aw => D.bad_le hv aw.1.1 aw.2
  have hI := D.ideal_le hv Ab (Option (Dg × Msg) → Dg)
  rw [hL]
  linarith

end Deriv

