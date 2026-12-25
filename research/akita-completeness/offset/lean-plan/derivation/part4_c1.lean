/-! ## Model M at C1: the offsets of `C1Ideal` derived from `H_side` and `H_off`

`C1Derived E` runs `C1Ideal` on offsets that are computed, by the rules of `soundness-final.md`
E0, from a side digest table and an offset table. `E : Enc N` is the layout of the derivation,
which `Model.lean` does not contain: which `H_off` input and which stream element serve each
offset of the ideal model, and which absorbed prefix is the key of each input. The three
properties that Lemma 1.1 uses are fields of `Enc`. -/

namespace C1

open Samp

/-- A side digest: 32 bytes. -/
abbrev Dg : Type := Fin (2 ^ 256)

/-- The part of an `H_off` input after the digest, `ℓ_s ‖ LE32(j)`: level, object, group and
chunk index, each below `2^32`. -/
abbrev OffLab : Type := Fin (2 ^ 32) × Fin (2 ^ 32) × Fin (2 ^ 32) × Fin (2 ^ 32)

/-- The offsets of two families as one family on the disjoint union of their indices. -/
def sumE (α β : Type) {X Y : Type} (eX : X ≃ (α → Zq)) (eY : Y ≃ (β → Zq)) :
    X × Y ≃ (α ⊕ β → Zq) :=
  (eX.prodCongr eY).trans (Equiv.sumArrowEquivProdArrow α β Zq).symm

/-- The indices of `Offs n nB`. -/
abbrev OffsIx (n nB : ℕ) : Type := (Fin n × Fin 128) ⊕ Fin nB

def offsE (n nB : ℕ) : Offs n nB ≃ (OffsIx n nB → Zq) :=
  sumE _ _ (Equiv.curry (Fin n) (Fin 128) Zq).symm (Equiv.refl _)

/-- The indices of the offsets of keys `T_h` and `E_h` at one level. -/
abbrev PairIx (nT nB nE nB' : ℕ) : Type := OffsIx nT nB ⊕ OffsIx nE nB'

def pairE (nT nB nE nB' : ℕ) : Offs nT nB × Offs nE nB' ≃ (PairIx nT nB nE nB' → Zq) :=
  sumE _ _ (offsE nT nB) (offsE nE nB')

/-- The indices of the `Z_q` offsets of one root phase: `Φ_1` to `Φ_5`. -/
abbrev PhIx : Type :=
  Fin 283136 ⊕ (PairIx 300 384 30 384 ⊕ (PairIx 96 384 12 384 ⊕ (PairIx 56 0 8 0 ⊕
    PairIx 56 0 7 0)))

abbrev PhTup : Type := Ph 1 × Ph 2 × Ph 3 × Ph 4 × Ph 5

def tupE : PhTup ≃ (PhIx → Zq) :=
  sumE _ _ (Equiv.refl (Fin 283136 → Zq))
    (sumE _ _ (pairE 300 384 30 384) (sumE _ _ (pairE 96 384 12 384)
      (sumE _ _ (pairE 56 0 8 0) (pairE 56 0 7 0))))

def tupOf (φ : (h : Fin 7) → Ph h.val) : PhTup :=
  (φ ⟨1, by norm_num⟩, φ ⟨2, by norm_num⟩, φ ⟨3, by norm_num⟩, φ ⟨4, by norm_num⟩,
    φ ⟨5, by norm_num⟩)

def ofTup (t : PhTup) : (h : ℕ) → Ph h
  | 0 => ()
  | 1 => t.1
  | 2 => t.2.1
  | 3 => t.2.2.1
  | 4 => t.2.2.2.1
  | 5 => t.2.2.2.2
  | _ + 6 => ()

theorem tupOf_ofTup (t : PhTup) : tupOf (fun h => ofTup t h.val) = t := rfl

theorem ofTup_tupOf (φ : (h : Fin 7) → Ph h.val) (h : Fin 7) : ofTup (tupOf φ) h.val = φ h := by
  fin_cases h <;> rfl

/-- The oracle answers of the ideal model that are not `Z_q` offsets: the setup scalars and, for
each root phase, the once-only answers and the proof-of-work and attempt answers of each
stage. -/
abbrev NonOff : Type :=
  (Fin (2 ^ 23) → Zq) × (Fin 256 → Front ×
    ((h : Fin 7) → (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h)))

/-- The indices of the `Z_q` offsets of the ideal model: those of `E_0`, in `Pre`, and those of
each root phase. -/
abbrev OffIx : Type := Fin 262528 ⊕ (Fin 256 × PhIx)

/-- The probability space of the ideal model `C1Ideal`. -/
abbrev IdealSp : Type := Pre × (Fin 256 → C1Spec.Phase)

/-- The answers of the ideal model, split into the offsets and the rest. -/
def splitE : IdealSp ≃ NonOff × (OffIx → Zq) where
  toFun ω :=
    ((ω.1.1, fun n => ((ω.2 n).1, fun h => ((ω.2 n).2 h).2)),
      Sum.elim ω.1.2 fun nj => tupE (tupOf fun h => ((ω.2 nj.1).2 h).1) nj.2)
  invFun z :=
    ((z.1.1, fun j => z.2 (Sum.inl j)),
      fun n => ((z.1.2 n).1, fun h =>
        (ofTup (tupE.symm fun j => z.2 (Sum.inr (n, j))) h.val, (z.1.2 n).2 h)))
  left_inv := by
    rintro ⟨g, ω⟩
    refine Prod.ext (Prod.ext rfl (funext fun j => rfl))
      (funext fun n => Prod.ext rfl (funext fun h => Prod.ext ?_ rfl))
    show ofTup (tupE.symm (tupE (tupOf fun h => ((ω n).2 h).1))) h.val = _
    rw [Equiv.symm_apply_apply]
    exact ofTup_tupOf _ h
  right_inv := by
    rintro ⟨a, v⟩
    refine Prod.ext (Prod.ext rfl (funext fun n => Prod.ext rfl (funext fun h => rfl)))
      (funext fun i => ?_)
    rcases i with j | ⟨n, j⟩
    · rfl
    · show tupE (tupOf fun h => ofTup (tupE.symm fun j => v (Sum.inr (n, j))) h.val) j
        = v (Sum.inr (n, j))
      rw [tupOf_ofTup, Equiv.apply_symm_apply]

/-- **The layout of the offset derivation at C1**, with the facts about it that Lemma 1.1 uses.
`N` bounds the number of `H_side` evaluations on the digest chains of the keys. -/
structure Enc (N : ℕ) where
  /-- The `H_off` inputs that a run can read: one per key, site and chunk. -/
  C : Type
  /-- The absorbed messages, in absorbed form. -/
  Msg : Type
  [fC : Fintype C]
  [dC : DecidableEq C]
  [fMsg : Fintype Msg]
  [dMsg : DecidableEq Msg]
  /-- The `H_off` input that serves an offset of the ideal model. -/
  ch : OffIx → C
  /-- The position of the offset among the 4,096 elements of its chunk. -/
  pos : OffIx → Fin 4096
  /-- The label `ℓ_s ‖ LE32(j)` of an `H_off` input. -/
  lab : C → OffLab
  /-- The order of the keys. -/
  rank : C → ℕ
  depth : ℕ
  /-- The absorbed prefix `π_s` at the key of an `H_off` input, as a function of the request, of
  the answers that are not offsets, and of the offsets. -/
  pre : Request → NonOff → (OffIx → Zq) → C → List Msg
  /-- Distinct offsets are distinct elements of the streams. -/
  addr_inj : Function.Injective fun i => (ch i, pos i)
  rank_lt : ∀ c, rank c < depth
  /-- The prefix of a key reads only the offsets of earlier keys. -/
  pre_past : ∀ x a v v' c, (∀ i, rank (ch i) < rank c → v i = v' i) → pre x a v c = pre x a v' c
  /-- Distinct `H_off` inputs of the layout differ in prefix or in label, whatever the answers:
  the offsets of the ideal model are indexed by (prefix, site, coordinate), as in M\*. -/
  sep : ∀ x a v, Function.Injective fun c => (pre x a v c, lab c)
  /-- The digest chains of the keys of one run make at most `N` `H_side` evaluations. -/
  count : ∀ x a v, #(prefixClosure (univ.image (pre x a v))) ≤ N

attribute [instance] Enc.fC Enc.dC Enc.fMsg Enc.dMsg

namespace Enc

variable {N : ℕ} (E : Enc N)

/-- The derivation of E0 on the layout `E`: `H_off` returns a chunk of 32,768 words, and the
chunk is sampled by `Samp.seqCap`. -/
def deriv (x : Request) :
    Deriv NonOff OffIx E.C Zq E.Msg OffLab (Chunk 4096) (Fin 4096) Blk where
  blocks := seqBlocks
  capB := capB
  sampB := sampB
  ch := E.ch
  pos := E.pos
  lab := E.lab
  rank := E.rank
  depth := E.depth
  z0 := 0
  pre := E.pre x

theorem valid (x : Request) : (E.deriv x).Valid ((99 / 2 ^ 32) ^ 8) N where
  blocks_bal := seqBlocks_bal 4096
  cap_of_samp := cap_of_samp
  samp_bal := samp_bal
  samp_none := uPr_fb.le
  addr_inj := E.addr_inj
  rank_lt := E.rank_lt
  pre_past := E.pre_past x
  sep := E.sep x
  count := E.count x

/-- **The offsets of model M**, as a function of the side digest table `Hs`, the offset table
`Ho` and the answers that are not offsets. -/
def offsets (x : Request) (Hs : Option (Dg × E.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (a : NonOff) : OffIx → Zq :=
  (E.deriv x).derive Hs Ho a

/-- **The derivation rule.** Offset `i` is element `pos i` of the capped sampler of E0 on the
stream `H_off(d, ℓ)`, where `ℓ` is the label of its input and `d` is the side digest of the
absorbed prefix at its key. The prefix is computed from the derived offsets. -/
theorem offsets_spec (x : Request) (Hs : Option (Dg × E.Msg) → Dg)
    (Ho : Dg × OffLab → Chunk 4096) (a : NonOff) (i : OffIx) :
    E.offsets x Hs Ho a i
      = seqCap (Ho (dig Hs (E.pre x a (E.offsets x Hs Ho a) (E.ch i)), E.lab (E.ch i)))
        (E.pos i) := by
  have h := congrFun ((E.deriv x).derive_fix (E.valid x) Hs Ho a) i
  rw [seqCap_eq]
  exact h.symm

end Enc

/-- **Model M at C1.** The ideal part is `C1Ideal`. The derived run reads the side digest table
and the offset table, computes every `Z_q` offset by `Enc.offsets`, and runs P_256 on these
offsets and on the other answers. The offset coordinates of `Pre` and of the phases are not
read. -/
def C1Derived {N : ℕ} (E : Enc N) : DerivedChainModel where
  toFoldChainModel := C1Ideal
  Derive := (Option (Dg × E.Msg) → Dg) × (Dg × OffLab → Chunk 4096)
  runDerived x g D ω :=
    C1Ideal.run x
      (splitE.symm ((splitE (g, ω)).1, E.offsets x D.1 D.2 (splitE (g, ω)).1)).1
      (splitE.symm ((splitE (g, ω)).1, E.offsets x D.1 D.2 (splitE (g, ω)).1)).2

theorem C1Derived_ideal {N : ℕ} (E : Enc N) : (C1Derived E).toFoldChainModel = C1Ideal := rfl

theorem card_offIx : Fintype.card OffIx = 91652480 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem card_prefixClosure_const {Msg ι : Type} [DecidableEq Msg] [Fintype ι]
    (f : ι → List Msg) (h : ∀ c, f c = []) : #(prefixClosure (univ.image f)) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨π, hπ, hp⟩ := mem_prefixClosure.1 ha
  obtain ⟨ρ, hρ, hq⟩ := mem_prefixClosure.1 hb
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hπ
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hρ
  rw [h c] at hp
  rw [h d] at hq
  rw [List.prefix_nil.1 hp, List.prefix_nil.1 hq]

/-- **The layouts are not vacuous.** A layout exists: one `H_off` input per offset, all at the
empty prefix, told apart by their labels. It is not the layout of the protocol. -/
theorem Enc.nonempty : Nonempty (Enc 1) := by
  have hcard : Fintype.card OffIx ≤ Fintype.card OffLab := by
    rw [card_offIx]
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨{
    C := OffIx
    Msg := Unit
    ch := id
    pos := fun _ => 0
    lab := f
    rank := fun _ => 0
    depth := 1
    pre := fun _ _ _ _ => []
    addr_inj := fun i j h => (Prod.ext_iff.1 h).1
    rank_lt := fun _ => Nat.zero_lt_one
    pre_past := fun _ _ _ _ _ _ => rfl
    sep := fun _ _ _ i j h => f.injective (Prod.ext_iff.1 h).2
    count := fun _ _ _ => ?_ }⟩
  exact card_prefixClosure_const _ fun _ => rfl

set_option synthInstance.maxSize 2048 in
set_option exponentiation.threshold 300 in
/-- **`completeness-final.md` Lemma 1.1, one-sided, at C1.** For every request, P_256 aborts
with derived offsets with probability at most its abort probability with ideal offsets, plus
`ε_samp = 91,652,480 · (99/2^32)^8`, plus `N² / 2^257`. -/
theorem transfer_N {N : ℕ} (E : Enc N) (x : (C1Derived E).Request) :
    uPr ((C1Derived E).Pre × (C1Derived E).Derive × (Fin 256 → (C1Derived E).Phase))
        (fun ω => (C1Derived E).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase))
          (fun ω => (C1Derived E).run x ω.1 ω.2 = none)
        + epsSamp + (N : ℝ) ^ 2 / 2 ^ 257 := by
  let sp : (C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase) ≃ NonOff × (OffIx → Zq) := splitE
  let Ab : NonOff × (OffIx → Zq) → Prop := fun z =>
    (C1Derived E).run x (sp.symm z).1 (sp.symm z).2 = none
  have h := (E.deriv x).transfer (E.valid x) (Dg := Dg) Ab
  let e : (C1Derived E).Pre × (C1Derived E).Derive × (Fin 256 → (C1Derived E).Phase)
      ≃ (NonOff × (OffIx → Zq)) × (Option (Dg × E.Msg) → Dg) × (Dg × OffLab → Chunk 4096) :=
    ⟨fun ω => (sp (ω.1, ω.2.2), ω.2.1),
      fun y => ((sp.symm y.1).1, y.2, (sp.symm y.1).2),
      fun ω => by simp only [Prod.mk.eta, Equiv.symm_apply_apply],
      fun y => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  have hL := (bal_equiv e).uPr
    (fun y : (NonOff × (OffIx → Zq)) × (Option (Dg × E.Msg) → Dg) ×
        (Dg × OffLab → Chunk 4096) => Ab (y.1.1, (E.deriv x).derive y.2.1 y.2.2 y.1.1))
  have hI := (bal_equiv sp.symm).uPr
    (fun ω : (C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase) =>
      (C1Derived E).run x ω.1 ω.2 = none)
  have hc : (Fintype.card OffIx : ℝ) * (99 / 2 ^ 32) ^ 8 = epsSamp := by
    rw [card_offIx]
    unfold epsSamp
    norm_num
  have hd : (2 : ℝ) * (Fintype.card Dg : ℝ) = 2 ^ 257 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hc, hd] at h
  refine le_of_eq_of_le hL (h.trans_eq ?_)
  rw [← hI]

/-- **The transfer hypothesis `hT` of `abortBound_of_transfer`**, for every layout whose digest
count is at most the count of `completeness-final.md` Lemma 1.2(c). -/
theorem hT {N : ℕ} (E : Enc N) (hN : N ≤ 4465382391808) (x : (C1Derived E).Request) :
    uPr ((C1Derived E).Pre × (C1Derived E).Derive × (Fin 256 → (C1Derived E).Phase))
        (fun ω => (C1Derived E).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase))
          (fun ω => (C1Derived E).run x ω.1 ω.2 = none)
        + epsSamp + epsColl := by
  have h := transfer_N E x
  have h1 : (N : ℝ) ^ 2 / 2 ^ 257 ≤ epsColl := by
    unfold epsColl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : (N : ℝ) ≤ 4465382391808 := by exact_mod_cast hN
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  exact h.trans (by gcongr)

/-- **Theorem 8.1 for model M from the ideal bound.** -/
theorem abortBound_derived {N : ℕ} (E : Enc N) (hN : N ≤ 4465382391808)
    (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1Derived E) :=
  abortBound_of_transfer (C1Derived E) hI (hT E hN)

end C1

end AkitaOffset

end

#print axioms AkitaOffset.fibre_adaptive
#print axioms AkitaOffset.dig_collision_le
#print axioms AkitaOffset.Deriv.derive_fix
#print axioms AkitaOffset.Deriv.transfer
#print axioms AkitaOffset.Samp.uPr_fb
#print axioms AkitaOffset.Samp.samp_bal
#print axioms AkitaOffset.Samp.seqCap_eq
#print axioms AkitaOffset.Samp.seqBlocks_bal
#print axioms AkitaOffset.C1.Enc.offsets_spec
#print axioms AkitaOffset.C1.C1Derived_ideal
#print axioms AkitaOffset.C1.Enc.nonempty
#print axioms AkitaOffset.C1.transfer_N
#print axioms AkitaOffset.C1.hT
#print axioms AkitaOffset.C1.abortBound_derived
