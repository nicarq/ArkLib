/-! ## Model M at C1 with the response offsets derived

`soundness-final.md` E0, E1, E6: the response offset `o^(h)` of an attempt at L2 to L5 is read
on the attempt's preview at `F_h`, the side digest after the attempt nonce and the accepted
proof-of-work nonce, with tag (level `h`, object 1, group 0). Coordinate `i` is byte `i mod 4096`
of chunk `⌊i / 4096⌋`, reduced to the window. -/

namespace C1

open Samp

/-- The number of ring elements of the response of level `h` (E1: 131,072, 65,536, 32,768 and
16,384 coordinates at L2 to L5). No other level has response offsets. -/
def wP : ℕ → ℕ
  | 2 => 1024
  | 3 => 512
  | 4 => 256
  | 5 => 128
  | _ => 0

theorem wP_le (h : ℕ) : wP h ≤ 1024 := by
  unfold wP
  split <;> norm_num

theorem wP_lev {h : ℕ} (hh : 0 < wP h) : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by
  unfold wP at hh
  split at hh <;> omega

/-- 245,760 response offsets per verification (E1). -/
theorem wsite_total : ∑ h : Fin 7, wP h.val * 128 = 245760 := by decide

/-- 60 window chunks per verification; with the 168 `Z_q` chunks these are the 228 SHAKE256 calls
of E1. -/
theorem wchunks_total : ∑ h : Fin 7, wP h.val * 128 / 4096 = 60 := by decide

/-! ### The response sampler (E0) -/

/-- The four bytes of a word, little-endian. -/
def wordBytes : Word ≃ (Fin 4 → Fin 256) :=
  (finCongr (by norm_num : 2 ^ 32 = 256 ^ 4)).trans finFunctionFinEquiv.symm

theorem wordBytes_val (w : Word) (j : Fin 4) :
    (wordBytes w j).val = w.val / 256 ^ j.val % 256 := rfl

/-- Byte `p` of a stream is byte `p mod 4` of word `⌊p / 4⌋`. -/
def bytePos (p : Fin 4096) : Fin (8 * 4096) × Fin 4 :=
  (⟨p.val / 4, by have := p.isLt; omega⟩, ⟨p.val % 4, Nat.mod_lt _ (by norm_num)⟩)

theorem bytePos_inj : Function.Injective bytePos := by
  intro p p' h
  have h1 : p.val / 4 = p'.val / 4 := congrArg (fun t => t.1.val) h
  have h2 : p.val % 4 = p'.val % 4 := congrArg (fun t => t.2.val) h
  exact Fin.ext (by omega)

def chunkBytes : Chunk 4096 ≃ (Fin (8 * 4096) × Fin 4 → Fin 256) :=
  (Equiv.piCongrRight fun _ => wordBytes).trans
    (Equiv.curry (Fin (8 * 4096)) (Fin 4) (Fin 256)).symm

/-- Byte `p` of the stream, for the first 4,096 bytes: what a window chunk reads. -/
def byteAt (s : Chunk 4096) (p : Fin 4096) : Fin 256 := chunkBytes s (bytePos p)

theorem byteAt_val (s : Chunk 4096) (p : Fin 4096) :
    (byteAt s p).val = (s (bytePos p).1).val / 256 ^ (p.val % 4) % 256 := rfl

/-- The first 4,096 bytes of a uniform stream are independent uniform bytes. -/
theorem byteAt_bal : Bal byteAt :=
  (bal_comp_inj bytePos bytePos_inj).comp (bal_equiv chunkBytes)

/-- The low 5 bits of a byte (W_3). -/
def red32 (b : Fin 256) : Fin 32 := ((finProdFinEquiv (m := 8) (n := 32)).symm b).2

theorem red32_val (b : Fin 256) : (red32 b).val = b.val % 32 := rfl

theorem red32_bal : Bal red32 :=
  (bal_snd (α := Fin 8) (β := Fin 32)).comp (bal_equiv (finProdFinEquiv (m := 8) (n := 32)).symm)

/-- The low 6 bits of a byte (W_4, W_5). -/
def red64 (b : Fin 256) : Fin 64 := ((finProdFinEquiv (m := 4) (n := 64)).symm b).2

theorem red64_val (b : Fin 256) : (red64 b).val = b.val % 64 := rfl

theorem red64_bal : Bal red64 :=
  (bal_snd (α := Fin 4) (β := Fin 64)).comp (bal_equiv (finProdFinEquiv (m := 4) (n := 64)).symm)

/-- The bytes that the response offset of one attempt of level `h` reads. -/
abbrev WinB (h : ℕ) : Type := Fin (wP h) → Fin 128 → Fin 256

/-- The answers of one attempt with the response offset replaced by the window value of the
bytes `p.2` (E0 table: `b`, `b mod 32`, `b mod 64`, `b mod 64` at L2 to L5; the model adds the
lower window end, `ok2` to `try5`). The other levels have no response offset. -/
def setAt : (h : ℕ) → At h × WinB h → At h
  | 0, p => p.1
  | 1, p => p.1
  | 2, p => (p.1.1, p.2)
  | 3, p => (p.1.1, fun r k => red32 (p.2 r k))
  | 4, p => (p.1.1, fun r k => red64 (p.2 r k))
  | 5, p => (p.1.1, fun r k => red64 (p.2 r k))
  | _ + 6, p => p.1

/-- **The window sampler is exactly uniform**: on uniform bytes the replaced answers are
uniform. No sampler term arises for the response offsets. -/
theorem setAt_two : setAt 2
    = Prod.map (Prod.fst : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256) → _)
      (id : WinB 2 → WinB 2) := rfl

theorem setAt_three : setAt 3
    = Prod.map (Prod.fst : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) → _)
      (fun (w : Fin 512 → Fin 128 → Fin 256) (r : Fin 512) (k : Fin 128) => red32 (w r k)) := rfl

theorem setAt_four : setAt 4
    = Prod.map (Prod.fst : (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64) → _)
      (fun (w : Fin 256 → Fin 128 → Fin 256) (r : Fin 256) (k : Fin 128) => red64 (w r k)) := rfl

theorem setAt_five : setAt 5
    = Prod.map (Prod.fst : (Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64) → _)
      (fun (w : Fin 128 → Fin 128 → Fin 256) (r : Fin 128) (k : Fin 128) => red64 (w r k)) := rfl

theorem bal_setAt : ∀ h, Bal (setAt h)
  | 0 => bal_fst (α := At 0) (β := WinB 0)
  | 1 => bal_fst (α := At 1) (β := WinB 1)
  | 2 => by
    rw [setAt_two]
    exact Bal.prodMap bal_fst bal_id
  | 3 => by
    rw [setAt_three]
    exact Bal.prodMap bal_fst (bal_pi2 (φ := red32) red32_bal)
  | 4 => by
    rw [setAt_four]
    exact Bal.prodMap bal_fst (bal_pi2 (φ := red64) red64_bal)
  | 5 => by
    rw [setAt_five]
    exact Bal.prodMap bal_fst (bal_pi2 (φ := red64) red64_bal)
  | n + 6 => bal_fst (α := At (n + 6)) (β := WinB (n + 6))

/-- The bytes of the response offsets of all attempts of all root phases. -/
abbrev WinV : Type := Fin 256 → (h : Fin 7) → Fin (C1Spec.Kx h + 1) → WinB h.val

/-- The answers that are not `Z_q` offsets, with every response offset replaced. -/
def setW (a : NonOff) (w : WinV) : NonOff :=
  (a.1, fun n => ((a.2 n).1, fun h => (((a.2 n).2 h).1,
    fun k => setAt h.val (((a.2 n).2 h).2 k, w n h k))))

/-- `setW` on the attempts of one level. -/
def setH (h : Fin 7)
    (p : ((Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h))
      × (Fin (C1Spec.Kx h + 1) → WinB h.val)) :
    (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h) :=
  (p.1.1, fun k => setAt h.val (p.1.2 k, p.2 k))

theorem bal_setH (h : Fin 7) : Bal (setH h) :=
  bal_keep (bal_zip fun _ : Fin (C1Spec.Kx h + 1) => bal_setAt h.val)

theorem bal_setG {S F : Type} [Fintype S] [Fintype F] :
    Bal (fun p : (S × (Fin 256 → F × ((h : Fin 7) →
        (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h)))) × WinV =>
      ((p.1.1, fun n => ((p.1.2 n).1, fun h => setH h ((p.1.2 n).2 h, p.2 n h))) :
        S × (Fin 256 → F × ((h : Fin 7) →
          (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h))))) :=
  bal_keep (bal_zip fun _ : Fin 256 => bal_keep (bal_zip bal_setH))

set_option synthInstance.maxSize 4096 in
/-- **Replacing the response offsets by window values of uniform bytes leaves the answers
uniform.** -/
theorem bal_setW : Bal (fun p : NonOff × WinV => setW p.1 p.2) := bal_setG

theorem setAt_setAt : ∀ (h : ℕ) (a : At h) (w' w : WinB h),
    setAt h (setAt h (a, w'), w) = setAt h (a, w)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | 2, _, _, _ => rfl
  | 3, _, _, _ => rfl
  | 4, _, _, _ => rfl
  | 5, _, _, _ => rfl
  | _ + 6, _, _, _ => rfl

/-- Replacing the response offsets forgets their earlier values. -/
theorem setW_setW (a : NonOff) (w' w : WinV) : setW (setW a w') w = setW a w :=
  Prod.ext rfl (funext fun _ => Prod.ext rfl (funext fun h => Prod.ext rfl
    (funext fun _ => setAt_setAt h.val _ _ _)))

/-- The indices of the response offsets: root phase, level, attempt, ring element,
coefficient. -/
abbrev WinIx : Type :=
  Fin 256 × (Σ h : Fin 7, Fin (C1Spec.Kx h + 1) × Fin (wP h.val) × Fin 128)

def curryW : (WinIx → Fin 256) ≃ WinV where
  toFun b n h k p c := b (n, ⟨h, k, p, c⟩)
  invFun w i := w i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  left_inv b := by
    funext ⟨n, ⟨h, k, p, c⟩⟩
    rfl
  right_inv w := rfl

theorem Kx_le (h : ℕ) : C1Spec.Kx h + 1 ≤ 4096 := by
  show (if h = 0 then 0 else 4095) + 1 ≤ 4096
  split_ifs <;> norm_num

/-- The attempt nonce of an attempt (E5: 12 bits). -/
def kIx (h : Fin 7) (k : Fin (C1Spec.Kx h + 1)) : Fin 4096 := Fin.castLE (Kx_le h.val) k

/-- The response offsets that exist before the attempts of level `m` of root phase `p`: those
of the lower levels of that phase. The others are set to 0. -/
def pastW (p : Option (Fin 256)) (m : ℕ) (b : WinIx → Fin 256) : WinIx → Fin 256 := fun i =>
  if some i.1 = p ∧ i.2.1.val < m then b i else 0

theorem pastW_congr (p : Option (Fin 256)) {m m' : ℕ} (hm : m ≤ m') {b b' : WinIx → Fin 256}
    (h : ∀ i, i.2.1.val < m' → b i = b' i) : pastW p m b = pastW p m b' := by
  funext i
  unfold pastW
  split_ifs with hc
  · exact h i (lt_of_lt_of_le hc.2 hm)
  · rfl

/-- The answers that are not offsets, with the response offsets of the past. -/
def aM (a : NonOff) (p : Option (Fin 256)) (m : ℕ) (b : WinIx → Fin 256) : NonOff :=
  setW a (curryW (pastW p m b))

theorem aM_congr (a : NonOff) (p : Option (Fin 256)) {m m' : ℕ} (hm : m ≤ m')
    {b b' : WinIx → Fin 256} (h : ∀ i, i.2.1.val < m' → b i = b' i) : aM a p m b = aM a p m b' := by
  unfold aM
  rw [pastW_congr p hm h]

theorem aM_setW (a : NonOff) (w' : WinV) (p : Option (Fin 256)) (m : ℕ) (b : WinIx → Fin 256) :
    aM (setW a w') p m b = aM a p m b := setW_setW a w' _

/-- The `H_off` inputs of the response offsets before validation: root phase, level, attempt
nonce and chunk index. -/
abbrev WRaw : Type := Fin 256 × Fin 7 × Fin 4096 × Fin 32

/-- The chunk exists: chunk `j` serves coordinates `4096 j` to `4096 j + 4095` of `o^(h)`. -/
def IsWIn (c : WRaw) : Prop := 4096 * c.2.2.2.val < wP c.2.1.val * 128

/-- The `H_off` inputs of the response offsets of one run of P_256: one per attempt preview of
L2 to L5 and chunk. -/
abbrev WIn : Type := {c : WRaw // IsWIn c}

/-- The label of a response input: level `h`, object 1 (resp), group 0, chunk index (E0). -/
def labW (c : WIn) : OffLab :=
  (Fin.castLE (by norm_num) c.1.2.1, Fin.castLE (by norm_num) (1 : Fin 8), ⟨0, by norm_num⟩,
    Fin.castLE (by norm_num) c.1.2.2.2)

theorem slen_one : ∀ l : Fin 6, slen l 1 = 0 := by decide

/-- What the specification leaves open or fixes only through the code, for the transcript with
previews. The fields of `Wire0` keep their meaning, with one change: for `r = 2h + 1`,
`body n r` is the part of the absorbs between the keys of ranks `2h` and `2h + 1` that follows
`pub n h` (the kept attempt nonce and its accepted proof-of-work nonce).
* `wperm`: the linear order of the response coefficients inside `o^(h)` (R3: the order of π),
  any bijection.
* `pub n h`: in root phase `n`, the absorbs on the live channel after the key `E_h` and before
  the attempt nonce of level `h` (`v_pub^(h)`, ϑ). Every attempt preview of the level starts
  from this live state (E6).
* `ctr n h k`: the absorbed form of the accepted proof-of-work nonce of attempt `k` of level
  `h` (one `absorb` call, K4).
Each of the functions receives the answers with the response offsets of the past only
(`aM`, `past`): that is enforced below, not assumed. -/
structure WireR0 extends Wire0 where
  wperm : (h : ℕ) → Fin (wP h) × Fin 128 ≃ Fin (wP h * 128)
  pub : Fin 256 → ℕ → Request → NonOff → (OffIx → Zq) → List Msg
  ctr : Fin 256 → ℕ → Fin 4096 → Request → NonOff → (OffIx → Zq) → Msg

namespace WireR0

variable (W : WireR0)

/-- The coordinate of a response offset inside `o^(h)`. -/
def wcrd (i : WinIx) : ℕ := (W.wperm i.2.1.val (i.2.2.2.1, i.2.2.2.2)).val

theorem wcrd_lt (i : WinIx) : W.wcrd i < wP i.2.1.val * 128 := Fin.isLt _

/-- The `H_off` input of a response offset: the preview of its attempt, chunk `⌊i / 4096⌋`. -/
def chw (i : WinIx) : WIn :=
  ⟨(i.1, i.2.1, kIx i.2.1 i.2.2.1,
      ⟨W.wcrd i / 4096, by
        have := W.wcrd_lt i
        have := wP_le i.2.1.val
        omega⟩),
    by
      show 4096 * (W.wcrd i / 4096) < wP i.2.1.val * 128
      have := W.wcrd_lt i
      omega⟩

/-- The byte of the chunk: `i mod 4096` (E0). -/
def posw (i : WinIx) : Fin 4096 := ⟨W.wcrd i % 4096, Nat.mod_lt _ (by norm_num)⟩

/-- Distinct response offsets read distinct bytes. -/
theorem waddr_inj : Function.Injective fun i => (W.chw i, W.posw i) := by
  rintro ⟨n, ⟨h, k, p, c⟩⟩ ⟨n', ⟨h', k', p', c'⟩⟩ hh
  obtain ⟨hc, hp⟩ := Prod.mk.inj hh
  have hc' : (W.chw (n, ⟨h, k, p, c⟩)).val = (W.chw (n', ⟨h', k', p', c'⟩)).val :=
    congrArg Subtype.val hc
  obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have h1' : n = n' := h1
  have h3' : h = h' := h3
  subst h1' h3'
  have hk : k = k' := Fin.castLE_injective _ h5
  subst hk
  have hd : (W.wperm h.val (p, c)).val / 4096 = (W.wperm h.val (p', c')).val / 4096 :=
    congrArg Fin.val h6
  have hm : (W.wperm h.val (p, c)).val % 4096 = (W.wperm h.val (p', c')).val % 4096 :=
    congrArg Fin.val hp
  have hcrd : W.wperm h.val (p, c) = W.wperm h.val (p', c') := Fin.ext (by omega)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((W.wperm h.val).injective hcrd)
  rfl

/-- `pub n h` on the answers of the past: the response offsets of the levels below `h` and the
`Z_q` offsets of the keys up to `E_h`. -/
def pubM (n : Fin 256) (h : ℕ) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : List W.Msg :=
  W.pub n h x (aM a (some n) h b) (past (some n) (2 * h + 1) v)

def ctrM (n : Fin 256) (h : ℕ) (k : Fin 4096) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : W.Msg :=
  W.ctr n h k x (aM a (some n) h b) (past (some n) (2 * h + 1) v)

/-- The absorbs of root phase `n` between the keys of ranks `r − 1` and `r`. For `r = 2h + 1`
they are `pub n h` and then `body n r`, which may read the response offsets of level `h`. -/
def stepX (n : Fin 256) (r : ℕ) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : List W.Msg :=
  (if r % 2 = 1 then W.pubM n (r / 2) x a b v else [])
    ++ W.body n r x (aM a (some n) ((r + 1) / 2) b) (past (some n) r v)

/-- The absorbs of root phase `n` on the live channel after its fold-0 nonce, up to the key of
rank `r`. -/
def tailX (n : Fin 256) (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    ℕ → List W.Msg
  | 0 => []
  | r + 1 => tailX n x a b v r ++ W.stepX n (r + 1) x a b v

/-- The absorbed prefix at the `Z_q` key of rank `r` of the transcript of root phase `p`, as
`Wire0.preK`, with the response offsets among the answers that the absorbs read. -/
def preKX (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    Option (Fin 256) → ℕ → List W.Msg
  | none, _ => W.head x (aM a none 0 b)
  | some n, r => W.head x (aM a none 0 b)
      ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)

/-- The live prefix from which the previews of level `h` of root phase `n` start. -/
def baseW (n : Fin 256) (h : ℕ) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : List W.Msg :=
  W.preKX x a b v (some n) (2 * h) ++ W.pubM n h x a b v

/-- **The absorbed prefix at `F_h` on the preview of an attempt** (E6): the live prefix, the
attempt nonce, the accepted proof-of-work nonce. -/
def winPre (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) (c : WIn) :
    List W.Msg :=
  W.baseW c.1.1 c.1.2.1.val x a b v
    ++ [W.nonce c.1.2.2.1, W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a b v]

/-- The absorbs of the transcript of root phase `n` up to the attempt nonce of L5. -/
def fullX (n : Fin 256) (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    List W.Msg :=
  W.preKX x a b v (some n) 10 ++ W.pubM n 5 x a b v

section Congr

variable (x : Request) (a : NonOff) {b b' : WinIx → Fin 256} {v v' : OffIx → Zq}

theorem pubM_congr (n : Fin 256) (h : ℕ) (hv : ∀ i, rkI i < 2 * h + 1 → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < h → b i = b' i) :
    W.pubM n h x a b v = W.pubM n h x a b' v' := by
  unfold pubM
  rw [aM_congr a (some n) le_rfl hb, past_congr (some n) le_rfl hv]

theorem ctrM_congr (n : Fin 256) (h : ℕ) (k : Fin 4096)
    (hv : ∀ i, rkI i < 2 * h + 1 → v i = v' i) (hb : ∀ i : WinIx, i.2.1.val < h → b i = b' i) :
    W.ctrM n h k x a b v = W.ctrM n h k x a b' v' := by
  unfold ctrM
  rw [aM_congr a (some n) le_rfl hb, past_congr (some n) le_rfl hv]

theorem stepX_congr (n : Fin 256) (r : ℕ) (hv : ∀ i, rkI i < r → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < (r + 1) / 2 → b i = b' i) :
    W.stepX n r x a b v = W.stepX n r x a b' v' := by
  unfold stepX
  rw [aM_congr a (some n) le_rfl hb, past_congr (some n) le_rfl hv]
  split_ifs with hr
  · rw [W.pubM_congr x a n (r / 2) (fun i hi => hv i (by omega)) fun i hi => hb i (by omega)]
  · rfl

theorem tailX_congr (n : Fin 256) :
    ∀ (r r' : ℕ), r ≤ r' → (∀ i, rkI i < r' → v i = v' i) →
      (∀ i : WinIx, i.2.1.val < (r' + 1) / 2 → b i = b' i) →
      W.tailX n x a b v r = W.tailX n x a b' v' r
  | 0, _, _, _, _ => rfl
  | r + 1, r', hr, hv, hb => by
    show W.tailX n x a b v r ++ W.stepX n (r + 1) x a b v
      = W.tailX n x a b' v' r ++ W.stepX n (r + 1) x a b' v'
    rw [tailX_congr n r r' (Nat.le_of_succ_le hr) hv hb,
      W.stepX_congr x a n (r + 1) (fun i hi => hv i (by omega)) fun i hi => hb i (by omega)]

/-- A `Z_q` key prefix reads only the offsets of keys of smaller rank and the response offsets
of the levels whose attempts are over. -/
theorem preKX_congr (p : Option (Fin 256)) (r : ℕ) (hr : p ≠ none → 1 ≤ r)
    (hv : ∀ i, rkI i < r → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < (r + 1) / 2 → b i = b' i) :
    W.preKX x a b v p r = W.preKX x a b' v' p r := by
  have h0 : aM a none 0 b = aM a none 0 b' :=
    aM_congr a none le_rfl fun i hi => absurd hi (Nat.not_lt_zero _)
  cases p with
  | none =>
    show W.head x (aM a none 0 b) = W.head x (aM a none 0 b')
    rw [h0]
  | some n =>
    show W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)
      = W.head x (aM a none 0 b')
        ++ (W.y0 x (aM a none 0 b') (past none 1 v') ++ W.nonce (ph n) :: W.tailX n x a b' v' r)
    rw [h0, past_congr none (hr (Option.some_ne_none n)) hv,
      W.tailX_congr x a n r r le_rfl hv hb]

/-- A preview prefix reads only the `Z_q` offsets of the keys up to `E_h` and the response
offsets of the lower levels. It reads no response offset of its own level. -/
theorem winPre_congr (c : WIn) (hv : ∀ i, rkI i < 2 * c.1.2.1.val + 1 → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < c.1.2.1.val → b i = b' i) :
    W.winPre x a b v c = W.winPre x a b' v' c := by
  unfold winPre baseW
  rw [W.pubM_congr x a _ _ hv hb, W.ctrM_congr x a _ _ _ hv hb,
    W.preKX_congr x a (some c.1.1) (2 * c.1.2.1.val)
      (fun _ => by
        have := wP_lev (h := c.1.2.1.val) (by
          have := c.2
          unfold IsWIn at this
          omega)
        omega)
      (fun i hi => hv i (by omega)) fun i hi => hb i (by omega)]

end Congr

section Prefix

variable (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq)

theorem tailX_prefix (n : Fin 256) {r r' : ℕ} (h : r ≤ r') :
    W.tailX n x a b v r <+: W.tailX n x a b v r' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem preKX_prefix (p : Option (Fin 256)) (r : ℕ) (hr : r ≤ 10) :
    W.preKX x a b v p r <+: W.fullX (p.getD 0) x a b v := by
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  cases p with
  | none => exact List.prefix_append _ _
  | some n =>
    obtain ⟨t, ht⟩ := W.tailX_prefix x a b v n hr
    refine ⟨t, ?_⟩
    show (W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)) ++ t
      = W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v 10)
    rw [← ht]
    simp

/-- The live prefix of every preview is a prefix of the transcript of its root phase. -/
theorem baseW_prefix (n : Fin 256) (h : ℕ) (hh : h ≤ 5) :
    W.baseW n h x a b v <+: W.fullX n x a b v := by
  rcases Nat.lt_or_ge h 5 with h4 | h5
  · have e : W.preKX x a b v (some n) (2 * h + 1)
        = W.baseW n h x a b v
          ++ W.body n (2 * h + 1) x (aM a (some n) ((2 * h + 1 + 1) / 2) b)
            (past (some n) (2 * h + 1) v) := by
      show W.head x (aM a none 0 b)
          ++ (W.y0 x (aM a none 0 b) (past none 1 v)
            ++ W.nonce (ph n) :: (W.tailX n x a b v (2 * h) ++ W.stepX n (2 * h + 1) x a b v))
        = (W.head x (aM a none 0 b)
          ++ (W.y0 x (aM a none 0 b) (past none 1 v)
            ++ W.nonce (ph n) :: W.tailX n x a b v (2 * h)) ++ W.pubM n h x a b v) ++ _
      unfold stepX
      simp only [show (2 * h + 1) % 2 = 1 by omega, ↓reduceIte, show (2 * h + 1) / 2 = h by omega]
      simp
    exact (List.prefix_append _ _).trans
      (e ▸ W.preKX_prefix x a b v (some n) (2 * h + 1) (by omega))
  · obtain rfl : h = 5 := le_antisymm hh h5
    exact List.prefix_rfl

end Prefix

section Unread

variable (x : Request) (a : NonOff) (w' : WinV) (b : WinIx → Fin 256) (v : OffIx → Zq)

theorem pubM_setW (n : Fin 256) (h : ℕ) : W.pubM n h x (setW a w') b v = W.pubM n h x a b v := by
  unfold pubM
  rw [aM_setW]

theorem ctrM_setW (n : Fin 256) (h : ℕ) (k : Fin 4096) :
    W.ctrM n h k x (setW a w') b v = W.ctrM n h k x a b v := by
  unfold ctrM
  rw [aM_setW]

theorem stepX_setW (n : Fin 256) (r : ℕ) :
    W.stepX n r x (setW a w') b v = W.stepX n r x a b v := by
  unfold stepX
  rw [aM_setW, pubM_setW]

theorem tailX_setW (n : Fin 256) : ∀ r, W.tailX n x (setW a w') b v r = W.tailX n x a b v r
  | 0 => rfl
  | r + 1 => by
    show W.tailX n x (setW a w') b v r ++ W.stepX n (r + 1) x (setW a w') b v
      = W.tailX n x a b v r ++ W.stepX n (r + 1) x a b v
    rw [tailX_setW n r, stepX_setW]

theorem preKX_setW (p : Option (Fin 256)) (r : ℕ) :
    W.preKX x (setW a w') b v p r = W.preKX x a b v p r := by
  cases p with
  | none =>
    show W.head x (aM (setW a w') none 0 b) = W.head x (aM a none 0 b)
    rw [aM_setW]
  | some n =>
    show W.head x (aM (setW a w') none 0 b)
        ++ (W.y0 x (aM (setW a w') none 0 b) (past none 1 v)
          ++ W.nonce (ph n) :: W.tailX n x (setW a w') b v r)
      = W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)
    rw [aM_setW, tailX_setW]

theorem winPre_setW (c : WIn) : W.winPre x (setW a w') b v c = W.winPre x a b v c := by
  unfold winPre baseW
  rw [preKX_setW, pubM_setW, ctrM_setW]

end Unread

/-! ### The combined layout: `Z_q` inputs and response inputs -/

/-- The absorbed prefix at the key of an `H_off` input. -/
def preX (x : Request) (a : NonOff) (o : (OffIx → Zq) × (WinIx → Fin 256)) :
    HIn ⊕ WIn → List W.Msg
  | .inl c => W.preKX x a o.2 o.1 c.1.1 (rk c.1.2.1 c.1.2.2.1)
  | .inr c => W.winPre x a o.2 o.1 c

def labX : HIn ⊕ WIn → OffLab
  | .inl c => lab c
  | .inr c => labW c

/-- The order of the keys of one transcript: `E_h` is `4h`, the previews of level `h` are
`4h + 1`, and `T_{h+1} = F_h` of the kept attempt is `4h + 2`. -/
def rankX : HIn ⊕ WIn → ℕ
  | .inl c => 2 * rk c.1.2.1 c.1.2.2.1
  | .inr c => 4 * c.1.2.1.val + 1

/-- **The offsets of model M on given streams**: the capped `Z_q` sampler on the chunks of the
`Z_q` inputs, and the bytes of the chunks of the response inputs (E0). -/
def decX (Ws : HIn ⊕ WIn → Chunk 4096) : (OffIx → Zq) × (WinIx → Fin 256) :=
  (fun i => capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i)),
    fun i => byteAt (Ws (.inr (W.chw i))) (W.posw i))

theorem sepZ (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    Function.Injective fun c : HIn => (W.preKX x a b v c.1.1 (rk c.1.2.1 c.1.2.2.1), lab c) := by
  rintro ⟨⟨p, l, o, j⟩, hc⟩ ⟨⟨p', l', o', j'⟩, hc'⟩ h
  obtain ⟨hpre, hlab⟩ := Prod.mk.inj h
  obtain ⟨hl, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨ho, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hj⟩ := Prod.mk.inj hlab
  have hl' : l = l' := Fin.castLE_injective _ hl
  have ho' : o = o' := Fin.castLE_injective _ ho
  have hj' : j = j' := Fin.castLE_injective _ hj
  subst hl' ho' hj'
  have hp : p = p' := by
    cases p with
    | none =>
      cases p' with
      | none => rfl
      | some n' => exact absurd (hc'.2.2 (hc.2.1 rfl)) (Option.some_ne_none n')
    | some n =>
      cases p' with
      | none => exact absurd (hc.2.2 (hc'.2.1 rfl)) (Option.some_ne_none n)
      | some n' =>
        have h1 := List.append_cancel_left hpre
        have h2 := List.append_cancel_left h1
        exact congrArg some (ph_inj (W.nonce_inj (List.cons.inj h2).1))
  subst hp
  rfl

theorem winPre_eq (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) (c : WIn) :
    W.winPre x a b v c
      = W.head x (aM a none 0 b) ++ (W.y0 x (aM a none 0 b) (past none 1 v)
        ++ W.nonce (ph c.1.1) :: (W.tailX c.1.1 x a b v (2 * c.1.2.1.val)
          ++ (W.pubM c.1.1 c.1.2.1.val x a b v
            ++ [W.nonce c.1.2.2.1, W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a b v]))) := by
  show (W.head x (aM a none 0 b) ++ (W.y0 x (aM a none 0 b) (past none 1 v)
      ++ W.nonce (ph c.1.1) :: W.tailX c.1.1 x a b v (2 * c.1.2.1.val))
        ++ W.pubM c.1.1 c.1.2.1.val x a b v) ++ _ = _
  simp

/-- **Freshness of the response inputs.** Two attempt previews with equal tags are the same
level and chunk. In two root phases their prefixes differ at the fold-0 nonce; in one root
phase they start from the same live prefix and differ at the attempt nonce. -/
theorem sepW (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    Function.Injective fun c : WIn => (W.winPre x a b v c, labW c) := by
  rintro ⟨⟨n, h, k, j⟩, hc⟩ ⟨⟨n', h', k', j'⟩, hc'⟩ hh
  obtain ⟨hpre, hlab⟩ := Prod.mk.inj hh
  obtain ⟨hl, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hj⟩ := Prod.mk.inj hlab
  have hl' : h = h' := Fin.castLE_injective _ hl
  have hj' : j = j' := Fin.castLE_injective _ hj
  subst hl' hj'
  rw [winPre_eq, winPre_eq] at hpre
  have h1 := List.append_cancel_left hpre
  have h2 := List.append_cancel_left h1
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  have hn : n = n' := ph_inj (W.nonce_inj h3)
  subst hn
  have h5 := List.append_cancel_left (List.append_cancel_left h4)
  have hk : k = k' := W.nonce_inj (List.cons.inj h5).1
  subst hk
  rfl

/-- No key prefix reads a response offset of the ideal model. -/
theorem preX_setW (x : Request) (a : NonOff) (w' : WinV)
    (o : (OffIx → Zq) × (WinIx → Fin 256)) : W.preX x (setW a w') o = W.preX x a o := by
  funext c
  rcases c with c | c
  · exact W.preKX_setW x a w' o.2 o.1 _ _
  · exact W.winPre_setW x a w' o.2 o.1 c

/-- **Distinct `H_off` inputs of the run differ in prefix or in tag.** A response input and a
`Z_q` input differ in the object field. -/
theorem sepX (x : Request) (a : NonOff) (o : (OffIx → Zq) × (WinIx → Fin 256)) :
    Function.Injective fun c => (W.preX x a o c, labX c) := by
  have hobj : ∀ (c : HIn) (c' : WIn), lab c ≠ labW c' := by
    intro c c' h
    have ho : c.1.2.2.1 = 1 :=
      Fin.castLE_injective (by norm_num : 8 ≤ 2 ^ 32) (congrArg (fun t : OffLab => t.2.1) h)
    have h1 := c.2.1
    rw [ho, slen_one] at h1
    exact Nat.not_lt_zero _ h1
  rintro (c | c) (c' | c') h
  · exact congrArg Sum.inl (W.sepZ x a o.2 o.1 h)
  · exact absurd (Prod.mk.inj h).2 (hobj c c')
  · exact absurd (Prod.mk.inj h).2.symm (hobj c' c)
  · exact congrArg Sum.inr (W.sepW x a o.2 o.1 h)

end WireR0

/-- The layout data with the one count that is read from the code, as `Wire.len_le`
(`completeness-final.md` Lemma 1.2, steps 1 to 4): the live channel of one root phase makes at
most 75,245 `absorb` calls with non-empty input. -/
structure WireR extends WireR0 where
  len_le : ∀ n x a b v, (toWireR0.fullX n x a b v).length ≤ 75245

namespace WireR

variable (W : WireR)

/-- **`completeness-final.md` Lemma 1.2 for the digest chains of all `H_off` inputs.** They
make at most 256 · 75,246 + 2 · (256 · 4 · 4,096) = 27,651,584 `H_side` evaluations: per root
phase the live chain, and per attempt preview of L2 to L5 the two steps of the attempt nonce
and of the accepted proof-of-work nonce. -/
theorem countX (x : Request) (a : NonOff) (o : (OffIx → Zq) × (WinIx → Fin 256)) :
    #(prefixClosure (univ.image (W.preX x a o))) ≤ 27651584 := by
  let S1 : Finset (List W.Msg) :=
    (univ : Finset (Fin 256)).biUnion fun n => (W.fullX n x a o.2 o.1).inits.toFinset
  let S2 : Finset (List W.Msg) :=
    (univ : Finset (Fin 256 × Fin 4 × Fin 4096)).biUnion fun t =>
      {W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1 ++ [W.nonce t.2.2],
        W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1
          ++ [W.nonce t.2.2, W.ctrM t.1 (t.2.1.val + 2) t.2.2 x a o.2 o.1]}
  have hsub : prefixClosure (univ.image (W.preX x a o)) ⊆ S1 ∪ S2 := by
    intro ρ
    rw [mem_prefixClosure, Finset.mem_union]
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      Finset.mem_biUnion, List.mem_toFinset, List.mem_inits, Finset.mem_insert,
      Finset.mem_singleton]
    rintro ⟨c, hp⟩
    rcases c with c | c
    · refine Or.inl ⟨c.1.1.getD 0, ?_⟩
      exact hp.trans (W.preKX_prefix x a o.2 o.1 _ _ (Nat.lt_succ_iff.1 (rk_lt _ _)))
    · have hlev := wP_lev (h := c.1.2.1.val) (by
        have := c.2
        unfold IsWIn at this
        omega)
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, c.1.2.1.val = j.val + 2 :=
        ⟨⟨c.1.2.1.val - 2, by omega⟩, by
          show c.1.2.1.val = c.1.2.1.val - 2 + 2
          omega⟩
      have hp' : ρ <+: (W.baseW c.1.1 c.1.2.1.val x a o.2 o.1 ++ [W.nonce c.1.2.2.1])
          ++ [W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a o.2 o.1] := by
        have e : W.preX x a o (Sum.inr c)
            = (W.baseW c.1.1 c.1.2.1.val x a o.2 o.1 ++ [W.nonce c.1.2.2.1])
              ++ [W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a o.2 o.1] := by
          show W.baseW c.1.1 c.1.2.1.val x a o.2 o.1
              ++ [W.nonce c.1.2.2.1, W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a o.2 o.1] = _
          simp
        rw [← e]
        exact hp
      rcases List.prefix_concat_iff.1 hp' with h1 | h1
      · refine Or.inr ⟨(c.1.1, j, c.1.2.2.1), Or.inr ?_⟩
        rw [h1, hj]
        simp
      · rcases List.prefix_concat_iff.1 h1 with h2 | h2
        · refine Or.inr ⟨(c.1.1, j, c.1.2.2.1), Or.inl ?_⟩
          rw [h2, hj]
        · refine Or.inl ⟨c.1.1, ?_⟩
          exact h2.trans (W.baseW_prefix x a o.2 o.1 _ _ (by omega))
  have h1 : #S1 ≤ 19262976 :=
    calc #S1 ≤ ∑ n : Fin 256, #((W.fullX n x a o.2 o.1).inits.toFinset) := Finset.card_biUnion_le
      _ ≤ ∑ _n : Fin 256, 75246 := Finset.sum_le_sum fun n _ => by
          refine (List.toFinset_card_le _).trans ?_
          rw [List.length_inits]
          exact Nat.succ_le_succ (W.len_le n x a o.2 o.1)
      _ = 19262976 := by simp
  have h2 : #S2 ≤ 8388608 :=
    calc #S2 ≤ ∑ t : Fin 256 × Fin 4 × Fin 4096,
            #({W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1 ++ [W.nonce t.2.2],
              W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1
                ++ [W.nonce t.2.2, W.ctrM t.1 (t.2.1.val + 2) t.2.2 x a o.2 o.1]}
              : Finset (List W.Msg)) := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin 256 × Fin 4 × Fin 4096, 2 := Finset.sum_le_sum fun t _ => Finset.card_le_two
      _ = 8388608 := by simp
  calc #(prefixClosure (univ.image (W.preX x a o))) ≤ #(S1 ∪ S2) := Finset.card_le_card hsub
    _ ≤ #S1 + #S2 := Finset.card_union_le _ _
    _ ≤ 27651584 := by omega

/-- The derivation of E0 and E1 for the request `x`, on the layout of the protocol with
previews. The second component of the answers, the ideal `Z_q` offsets, is not read. -/
def xd (x : Request) :
    XDeriv (NonOff × (OffIx → Zq)) ((OffIx → Zq) × (WinIx → Fin 256)) (HIn ⊕ WIn) W.Msg OffLab
      (Chunk 4096) where
  dec := W.decX
  lab := WireR0.labX
  rank := WireR0.rankX
  depth := 26
  w0 := fun _ => 0
  pre a o := W.preX x a.1 o

theorem validX (x : Request) : (W.xd x).Valid 27651584 where
  rank_lt c := by
    rcases c with c | c
    · show 2 * rk c.1.2.1 c.1.2.2.1 < 26
      have := rk_lt c.1.2.1 c.1.2.2.1
      omega
    · show 4 * c.1.2.1.val + 1 < 26
      have := c.1.2.1.isLt
      omega
  pre_past a Ws Ws' c h := by
    rcases c with c | c
    · refine W.preKX_congr x a.1 c.1.1 _ (fun hp => rk_pos _ _ fun e => hp (c.2.2.2 e))
        (fun i hi => ?_) fun i hi => ?_
      · show capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i))
          = capB (seqBlocks (Ws' (.inl (W.ch i))) (W.pos i))
        rw [h (.inl (W.ch i)) (by
          show 2 * rkI i < 2 * rk c.1.2.1 c.1.2.2.1
          omega)]
      · show byteAt (Ws (.inr (W.chw i))) (W.posw i) = byteAt (Ws' (.inr (W.chw i))) (W.posw i)
        rw [h (.inr (W.chw i)) (by
          show 4 * i.2.1.val + 1 < 2 * rk c.1.2.1 c.1.2.2.1
          omega)]
    · refine W.winPre_congr x a.1 c (fun i hi => ?_) fun i hi => ?_
      · show capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i))
          = capB (seqBlocks (Ws' (.inl (W.ch i))) (W.pos i))
        rw [h (.inl (W.ch i)) (by
          show 2 * rkI i < 4 * c.1.2.1.val + 1
          omega)]
      · show byteAt (Ws (.inr (W.chw i))) (W.posw i) = byteAt (Ws' (.inr (W.chw i))) (W.posw i)
        rw [h (.inr (W.chw i)) (by
          show 4 * i.2.1.val + 1 < 4 * c.1.2.1.val + 1
          omega)]
  sep a o := W.sepX x a.1 o
  count a o := W.countX x a.1 o

/-- The streams that the run reads: one chunk per `H_off` input. -/
def streams (x : Request) (Hs : Option (Dg × W.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (z : NonOff × (OffIx → Zq)) : HIn ⊕ WIn → Chunk 4096 :=
  (W.xd x).words Hs Ho z

/-- The answers of the ideal format on which the run with derived offsets is `C1Ideal.run`:
the `Z_q` offsets and the response offsets are those of the streams. -/
def runOn (Ws : HIn ⊕ WIn → Chunk 4096) (a : NonOff) : IdealSp :=
  splitE.symm (setW a (curryW (W.decX Ws).2), (W.decX Ws).1)

/-- **The run with derived offsets reads no offset of the ideal model**: neither a `Z_q` offset
nor a response offset. Its input is the same after any change of both. -/
theorem runOn_unread (x : Request) (Hs : Option (Dg × W.Msg) → Dg)
    (Ho : Dg × OffLab → Chunk 4096) (a : NonOff) (w' : WinV) (v v' : OffIx → Zq) :
    W.runOn (W.streams x Hs Ho (setW a w', v')) (setW a w') = W.runOn (W.streams x Hs Ho (a, v)) a := by
  have hp : (W.xd x).pass Hs Ho (setW a w', v') = (W.xd x).pass Hs Ho (a, v) := by
    funext Ws c
    show Ho (dig Hs (W.preX x (setW a w') (W.decX Ws) c), WireR0.labX c)
      = Ho (dig Hs (W.preX x a (W.decX Ws) c), WireR0.labX c)
    rw [W.preX_setW]
  have hs : W.streams x Hs Ho (setW a w', v') = W.streams x Hs Ho (a, v) := by
    unfold streams XDeriv.words
    rw [hp]
  unfold runOn
  rw [hs, setW_setW]

/-- **The derivation rule for the `Z_q` offsets**, as `Enc.offsets_spec`, with the prefix
computed from the derived `Z_q` offsets and the derived response offsets. -/
theorem zoff_spec (x : Request) (Hs : Option (Dg × W.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (z : NonOff × (OffIx → Zq)) (i : OffIx) :
    (W.decX (W.streams x Hs Ho z)).1 i
      = seqCap (Ho (dig Hs (W.preKX x z.1 (W.decX (W.streams x Hs Ho z)).2
          (W.decX (W.streams x Hs Ho z)).1 (adr i).1 (rkI i)), lab (W.ch i))) (W.pos i) := by
  have h := congrFun ((W.xd x).words_fix (W.validX x) Hs Ho z) (Sum.inl (W.ch i))
  rw [seqCap_eq]
  exact congrArg (fun s => capB (seqBlocks s (W.pos i))) h.symm

/-- **The derivation rule for the response offsets.** The byte of response offset `i` is byte
`posw i` of `H_off(d, ℓ)`, where `ℓ` is the tag of its level with object 1 and its chunk index,
and `d` is the side digest of the prefix at `F_h` on the preview of its attempt. -/
theorem woff_spec (x : Request) (Hs : Option (Dg × W.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (z : NonOff × (OffIx → Zq)) (i : WinIx) :
    (W.decX (W.streams x Hs Ho z)).2 i
      = byteAt (Ho (dig Hs (W.winPre x z.1 (W.decX (W.streams x Hs Ho z)).2
          (W.decX (W.streams x Hs Ho z)).1 (W.chw i)), labW (W.chw i))) (W.posw i) := by
  have h := congrFun ((W.xd x).words_fix (W.validX x) Hs Ho z) (Sum.inr (W.chw i))
  exact congrArg (fun s => byteAt s (W.posw i)) h.symm

/-- The tag, the chunk and the byte of a response offset, and its attempt. -/
theorem chw_spec (i : WinIx) :
    (labW (W.chw i)).1.val = i.2.1.val ∧ (labW (W.chw i)).2.1.val = 1
      ∧ (labW (W.chw i)).2.2.1.val = 0 ∧ (labW (W.chw i)).2.2.2.val = W.wcrd i / 4096
      ∧ (W.posw i).val = W.wcrd i % 4096 ∧ (W.chw i).1.1 = i.1
      ∧ (W.chw i).1.2.2.1.val = i.2.2.1.val :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A dummy `Deriv` on the `Z_q` inputs, to reuse `Deriv.ideal_le`: only its sampler fields and
`addr_inj` are read. -/
def d0 : Deriv (NonOff × (WIn → Chunk 4096)) OffIx HIn Zq Unit HIn (Chunk 4096) (Fin 4096) Blk where
  blocks := seqBlocks
  capB := capB
  sampB := sampB
  ch := W.ch
  pos := W.pos
  lab := id
  rank := fun _ => 0
  depth := 1
  z0 := 0
  pre := fun _ _ _ => []

theorem valid0 : W.d0.Valid ((99 / 2 ^ 32) ^ 8) 1 where
  blocks_bal := seqBlocks_bal 4096
  cap_of_samp := cap_of_samp
  samp_bal := samp_bal
  samp_none := uPr_fb.le
  addr_inj := W.addr_inj
  rank_lt _ := Nat.zero_lt_one
  pre_past _ _ _ _ _ := rfl
  sep _ _ := fun _ _ h => (Prod.mk.inj h).2
  count _ _ := card_prefixClosure_const _ fun _ => rfl

/-- The bytes that the response offsets read on uniform chunks are independent and uniform. -/
theorem wbytes_bal :
    Bal (fun Ww : WIn → Chunk 4096 => fun i => byteAt (Ww (W.chw i)) (W.posw i)) :=
  bal_read byteAt byteAt_bal (fun i => (W.chw i, W.posw i)) W.waddr_inj

set_option synthInstance.maxSize 4096 in
/-- **Sampler step of Lemma 1.1 (M_1 to M\*), with the response offsets.** On independent
uniform chunks, one per `H_off` input, the run with derived offsets aborts with at most the
ideal probability plus `ε_samp`. The `Z_q` offsets cost the cap of the sampler
(`Deriv.ideal_le`); the response offsets cost nothing (`bal_setW`, `wbytes_bal`). -/
theorem ideal_le (x : Request) :
    uPr ((NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096))
        (fun y => C1Ideal.run x (W.runOn y.2 y.1.1).1 (W.runOn y.2 y.1.1).2 = none)
      ≤ uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Ideal.run x ω.1 ω.2 = none)
        + epsSamp := by
  let Ab : (NonOff × (WIn → Chunk 4096)) × (OffIx → Zq) → Prop := fun z =>
    C1Ideal.run x
      (splitE.symm (setW z.1.1 (curryW fun i => byteAt (z.1.2 (W.chw i)) (W.posw i)), z.2)).1
      (splitE.symm (setW z.1.1 (curryW fun i => byteAt (z.1.2 (W.chw i)) (W.posw i)), z.2)).2
        = none
  have h1 := W.d0.ideal_le W.valid0 Ab Unit
  let σ : (NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096)
      ≃ (((NonOff × (WIn → Chunk 4096)) × (OffIx → Zq)) × Unit) × (HIn → Chunk 4096) :=
    ⟨fun y => ((((y.1.1, fun c => y.2 (.inr c)), y.1.2), ()), fun c => y.2 (.inl c)),
      fun z => ((z.1.1.1.1, z.1.1.2), Sum.elim z.2 z.1.1.1.2),
      fun y => Prod.ext rfl (funext fun c => by cases c <;> rfl),
      fun _ => rfl⟩
  have h2 := (bal_equiv σ).uPr
    (fun y : (((NonOff × (WIn → Chunk 4096)) × (OffIx → Zq)) × Unit) × (HIn → Chunk 4096) =>
      Ab (y.1.1.1, W.d0.capvec y.2))
  have hΨ := bal_setW.comp
    (Bal.prodMap (bal_id (α := NonOff)) ((bal_equiv curryW).comp W.wbytes_bal))
  have h3 := (Bal.prodMap hΨ (bal_id (α := OffIx → Zq))).uPr
    (fun z : NonOff × (OffIx → Zq) => C1Ideal.run x (splitE.symm z).1 (splitE.symm z).2 = none)
  have h4 := (bal_equiv splitE.symm).uPr
    (fun ω : Pre × (Fin 256 → C1Spec.Phase) => C1Ideal.run x ω.1 ω.2 = none)
  have hc : (Fintype.card OffIx : ℝ) * (99 / 2 ^ 32) ^ 8 = epsSamp := by
    rw [card_offIx]
    unfold epsSamp
    norm_num
  rw [hc] at h1
  refine le_of_eq_of_le h2 (h1.trans_eq ?_)
  rw [← h4]
  exact congrArg (· + epsSamp) h3

end WireR

/-- **Model M at C1 with every offset derived.** The ideal part is `C1Ideal`. The derived run
reads the side digest table and the offset table, computes every `Z_q` offset and the response
offset of every attempt preview of L2 to L5 (`WireR.zoff_spec`, `WireR.woff_spec`), and runs
P_256 on these offsets and on the other answers. The offset coordinates of `Pre` and of the
phases, and the response offsets inside the attempt answers, are not read. -/
def C1DerivedR (W : WireR) : DerivedChainModel where
  toFoldChainModel := C1Ideal
  Derive := (Option (Dg × W.Msg) → Dg) × (Dg × OffLab → Chunk 4096)
  runDerived x g D ω :=
    C1Ideal.run x
      (W.runOn (W.streams x D.1 D.2 (splitE (g, ω))) (splitE (g, ω)).1).1
      (W.runOn (W.streams x D.1 D.2 (splitE (g, ω))) (splitE (g, ω)).1).2

theorem C1DerivedR_ideal (W : WireR) : (C1DerivedR W).toFoldChainModel = C1Ideal := rfl

set_option synthInstance.maxSize 4096 in
set_option exponentiation.threshold 300 in
/-- **`completeness-final.md` Lemma 1.1, one-sided, at C1, with the response offsets derived.**
For every request, P_256 aborts with all offsets derived with probability at most its abort
probability with ideal offsets, plus `ε_samp`, plus `27,651,584² / 2^257`. -/
theorem transferR_N (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1DerivedR W).Pre × (Fin 256 → (C1DerivedR W).Phase))
          (fun ω => (C1DerivedR W).run x ω.1 ω.2 = none)
        + epsSamp + (27651584 : ℝ) ^ 2 / 2 ^ 257 := by
  let X : (NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096) → Prop := fun y =>
    C1Ideal.run x (W.runOn y.2 y.1.1).1 (W.runOn y.2 y.1.1).2 = none
  have h := (W.xd x).transfer (W.validX x) (Dg := Dg) X
  let e : (C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase)
      ≃ (NonOff × (OffIx → Zq)) × (Option (Dg × W.Msg) → Dg) × (Dg × OffLab → Chunk 4096) :=
    ⟨fun ω => (splitE (ω.1, ω.2.2), ω.2.1),
      fun y => ((splitE.symm y.1).1, y.2, (splitE.symm y.1).2),
      fun ω => by simp only [Prod.mk.eta, Equiv.symm_apply_apply],
      fun y => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  have hL := (bal_equiv e).uPr
    (fun y : (NonOff × (OffIx → Zq)) × (Option (Dg × W.Msg) → Dg) ×
        (Dg × OffLab → Chunk 4096) => X (y.1, (W.xd x).words y.2.1 y.2.2 y.1))
  have hI : uPr ((NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096)) X
      ≤ uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Ideal.run x ω.1 ω.2 = none)
        + epsSamp := W.ideal_le x
  have hd : (2 : ℝ) * (Fintype.card Dg : ℝ) = 2 ^ 257 := by
    rw [Fintype.card_fin]
    norm_num
  have hN : ((27651584 : ℕ) : ℝ) = 27651584 := by norm_num
  rw [hd, hN] at h
  have h5 : uPr ((NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096)) X
        + (27651584 : ℝ) ^ 2 / 2 ^ 257
      ≤ uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Ideal.run x ω.1 ω.2 = none)
        + epsSamp + (27651584 : ℝ) ^ 2 / 2 ^ 257 := add_le_add hI le_rfl
  exact le_of_eq_of_le hL (h.trans h5)

/-- **The transfer hypothesis `hT` of `abortBound_of_transfer`** for the model with every
offset derived: 27,651,584 is below the count of `completeness-final.md` Lemma 1.2(a),
50,721,536, and so below the count of Lemma 1.2(c) in `epsColl`. -/
theorem hT_R (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1DerivedR W).Pre × (Fin 256 → (C1DerivedR W).Phase))
          (fun ω => (C1DerivedR W).run x ω.1 ω.2 = none)
        + epsSamp + epsColl := by
  have h := transferR_N W x
  have h1 : (27651584 : ℝ) ^ 2 / 2 ^ 257 ≤ epsColl := by
    unfold epsColl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) 2
  exact h.trans (by gcongr)

/-- The count of the model is within the budget of Lemma 1.2(a) and of Lemma 1.2(c). -/
theorem count_le : 27651584 ≤ 50721536 ∧ 50721536 ≤ 4465382391808
    ∧ 27651584 = 256 * 75246 + 2 * (256 * 4 * 4096) := by norm_num

/-- **Theorem 8.1 for model M with the `Z_q` offsets and the response offsets derived, from
the ideal bound.** -/
theorem abortBound_R (W : WireR) (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1DerivedR W) :=
  abortBound_of_transfer (C1DerivedR W) hI (hT_R W)

/-- **The layout data are not vacuous.** -/
theorem WireR.nonempty : Nonempty WireR :=
  ⟨{ Msg := Fin 8 → Fin 256
     nonce := lebWord
     nonce_inj := lebWord_inj
     perm := fun _ _ => Equiv.refl _
     head := fun _ _ => []
     y0 := fun _ _ _ => []
     body := fun _ _ _ _ _ => []
     wperm := fun _ => finProdFinEquiv
     pub := fun _ _ _ _ _ => []
     ctr := fun _ _ _ _ _ _ => fun _ => 0
     len_le := fun n x a b v => by
       simp [WireR0.fullX, WireR0.preKX, WireR0.tailX, WireR0.stepX, WireR0.pubM] }⟩

end C1

end AkitaOffset

end

#print axioms AkitaOffset.bal_piMap
#print axioms AkitaOffset.XDeriv.words_fix
#print axioms AkitaOffset.XDeriv.transfer
#print axioms AkitaOffset.C1.wsite_total
#print axioms AkitaOffset.C1.wchunks_total
#print axioms AkitaOffset.C1.byteAt_val
#print axioms AkitaOffset.C1.byteAt_bal
#print axioms AkitaOffset.C1.red32_bal
#print axioms AkitaOffset.C1.red64_bal
#print axioms AkitaOffset.C1.bal_setAt
#print axioms AkitaOffset.C1.bal_setW
#print axioms AkitaOffset.C1.WireR0.waddr_inj
#print axioms AkitaOffset.C1.WireR0.preKX_congr
#print axioms AkitaOffset.C1.WireR0.winPre_congr
#print axioms AkitaOffset.C1.WireR0.sepW
#print axioms AkitaOffset.C1.WireR0.sepX
#print axioms AkitaOffset.C1.WireR.countX
#print axioms AkitaOffset.C1.WireR.validX
#print axioms AkitaOffset.C1.WireR.zoff_spec
#print axioms AkitaOffset.C1.WireR.woff_spec
#print axioms AkitaOffset.C1.WireR.chw_spec
#print axioms AkitaOffset.C1.WireR.runOn_unread
#print axioms AkitaOffset.C1.WireR.wbytes_bal
#print axioms AkitaOffset.C1.WireR.ideal_le
#print axioms AkitaOffset.C1.C1DerivedR_ideal
#print axioms AkitaOffset.C1.transferR_N
#print axioms AkitaOffset.C1.hT_R
#print axioms AkitaOffset.C1.count_le
#print axioms AkitaOffset.C1.abortBound_R
#print axioms AkitaOffset.C1.WireR.nonempty
