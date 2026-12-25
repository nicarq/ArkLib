/-! ## The capped `Z_q` sampler of `soundness-final.md` E0

A chunk is a stream of 32-bit words. Element 0 starts at word 0, and each later element starts at
the word after the last word its predecessor read. An element takes the first word below `q`; if
8 consecutive words are all at least `q`, it takes the eighth word mod `q`. `seqCap` is this
sampler on a chunk of `P` elements, which reads at most `8 * P` words. A chunk of E0 has
`P = 4096` and reads at most 131,072 bytes.

`seqBlocks` rearranges a stream into one block of 8 words per element: the words that the
element reads, then words that no element reads, taken from the end of the stream.
`seqBlocks_bal` shows that the rearrangement is a bijection, and `seqCap_eq` that the sampler is
the block sampler `capB` on the rearranged stream. So on a uniform stream the elements are
independent, each with the law of `capB` on a uniform block. -/

namespace Samp

open C1 (q Zq)

/-- A 32-bit word. -/
abbrev Word : Type := Fin (2 ^ 32)

/-- The 8 words that one element can read. -/
abbrev Blk : Type := Fin 8 → Word

/-- The words of a chunk of `P` elements that the sampler can read. -/
abbrev Chunk (P : ℕ) : Type := Fin (8 * P) → Word

/-- Among the 8 words from position `a`, the index of the word that an element takes: the first
word below `q`, or the eighth. -/
def lastRd (s : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : ∃ t, t < 8 ∧ s (a + t) < q then Nat.find h else 7

theorem lastRd_lt (s : ℕ → ℕ) (a : ℕ) : lastRd s a < 8 := by
  unfold lastRd
  split_ifs with h
  · exact (Nat.find_spec h).1
  · norm_num

theorem lastRd_ge (s : ℕ → ℕ) (a t : ℕ) (ht : t < lastRd s a) : q ≤ s (a + t) := by
  have h8 := lastRd_lt s a
  unfold lastRd at ht
  split_ifs at ht with h
  · have h1 := Nat.find_min h ht
    have h2 := (Nat.find_spec h).1
    by_contra hc
    exact h1 ⟨by omega, not_le.1 hc⟩
  · by_contra hc
    exact h ⟨t, by omega, not_le.1 hc⟩

theorem lastRd_hit (s : ℕ → ℕ) (a : ℕ) :
    s (a + lastRd s a) < q ∨ (lastRd s a = 7 ∧ ∀ t, t < 8 → q ≤ s (a + t)) := by
  by_cases h : ∃ t, t < 8 ∧ s (a + t) < q
  · left
    unfold lastRd
    rw [dite_eq_left h]
    exact (Nat.find_spec h).2
  · right
    refine ⟨by unfold lastRd; rw [dite_eq_right h], fun t ht => ?_⟩
    by_contra hc
    exact h ⟨t, ht, not_le.1 hc⟩

theorem lastRd_unique (s : ℕ → ℕ) (a L : ℕ) (hL : L < 8) (h1 : ∀ t, t < L → q ≤ s (a + t))
    (h2 : s (a + L) < q ∨ L = 7) : lastRd s a = L := by
  by_cases h : ∃ t, t < 8 ∧ s (a + t) < q
  · unfold lastRd
    rw [dite_eq_left h]
    rcases h2 with h2 | h2
    · exact (Nat.find_eq_iff h).2 ⟨⟨hL, h2⟩, fun n hn hc => absurd hc.2 (not_lt.2 (h1 n hn))⟩
    · have h3 := Nat.find_spec h
      by_contra hne
      exact absurd h3.2 (not_lt.2 (h1 _ (by omega)))
  · unfold lastRd
    rw [dite_eq_right h]
    rcases h2 with h2 | h2
    · exact absurd ⟨L, hL, h2⟩ h
    · exact h2.symm

/-! ### One block -/

/-- A block as a sequence of natural numbers. -/
def bs (b : Blk) : ℕ → ℕ := fun t => if h : t < 8 then (b ⟨t, h⟩).val else 0

/-- **The capped sampler on one block**: the first word below `q`, else the eighth word mod
`q`. -/
def capB (b : Blk) : Zq := ((bs b (lastRd (bs b) 0) : ℕ) : Zq)

/-- The block reaches the cap: all 8 words are at least `q`. -/
def fbB (b : Blk) : Prop := ∀ t : Fin 8, q ≤ (b t).val

/-- The sampler without the cap. -/
def sampB (b : Blk) : Option Zq := if fbB b then none else some (capB b)

theorem cap_of_samp (b : Blk) (z : Zq) (h : sampB b = some z) : capB b = z := by
  unfold sampB at h
  split_ifs at h
  exact Option.some.inj h

theorem card_of_mem_iff {α : Type} (S T : Finset α) (h : ∀ x, x ∈ S ↔ x ∈ T) : #S = #T := by
  rw [Finset.ext h]

theorem card_word_ge : #(univ.filter fun w : Word => q ≤ w.val) = 99 := by
  have h : (univ.filter fun w : Word => q ≤ w.val)
      = Finset.Ici (⟨q, by norm_num [q]⟩ : Word) := by
    ext w
    simp [Fin.le_def]
  rw [h, Fin.card_Ici]
  norm_num [q]

/-- **A block reaches the cap with probability `(99 / 2^32)^8`.** -/
theorem uPr_fb : uPr Blk (fun b => sampB b = none) = (99 / 2 ^ 32) ^ 8 := by
  rw [uPr_def, card_of_mem_iff _ (Fintype.piFinset fun _ : Fin 8 =>
    univ.filter fun w : Word => q ≤ w.val) fun b => by
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      unfold sampB fbB
      split_ifs with h <;> simp [h], Fintype.card_piFinset]
  simp only [card_word_ge, prod_const, card_univ, Fintype.card_fin, Fintype.card_pi]
  norm_num

/-- Translation by `c` of a word below `q`; the other words are fixed. -/
def shW (c : Zq) (w : Word) : Word :=
  if w.val < q then ⟨((w.val : Zq) + c).val, (ZMod.val_lt _).trans (by norm_num [q])⟩ else w

theorem shW_lt (c : Zq) (w : Word) : (shW c w).val < q ↔ w.val < q := by
  unfold shW
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ZMod.val_lt (n := q) _⟩
  · rfl

theorem shW_cast (c : Zq) (w : Word) (h : w.val < q) :
    (((shW c w).val : ℕ) : Zq) = (w.val : Zq) + c := by
  unfold shW
  rw [ite_eq_left h]
  exact ZMod.natCast_zmod_val (n := q) _

theorem shW_inj (c : Zq) : Function.Injective (shW c) := by
  intro w w' hww
  have h1 := shW_lt c w
  have h2 := shW_lt c w'
  rw [hww] at h1
  by_cases h : w.val < q
  · have h' : w'.val < q := h2.1 (h1.2 h)
    have e1 := shW_cast c w h
    have e2 := shW_cast c w' h'
    rw [hww, e2] at e1
    have e3 : ((w'.val : ℕ) : Zq) = ((w.val : ℕ) : Zq) := add_right_cancel e1
    have e4 := congrArg ZMod.val e3
    rw [ZMod.val_natCast_of_lt h, ZMod.val_natCast_of_lt h'] at e4
    exact Fin.ext e4.symm
  · have h' : ¬ w'.val < q := fun hc => h (h1.1 (h2.2 hc))
    unfold shW at hww
    rw [ite_eq_right h, ite_eq_right h'] at hww
    exact hww

/-- Translation of a block. -/
def shB (c : Zq) (b : Blk) : Blk := fun t => shW c (b t)

theorem bs_shB_lt (c : Zq) (b : Blk) (t : ℕ) (ht : t < 8) :
    bs (shB c b) t < q ↔ bs b t < q := by
  simp only [bs, dite_eq_left ht, shB]
  exact shW_lt c _

theorem lastRd_shB (c : Zq) (b : Blk) : lastRd (bs (shB c b)) 0 = lastRd (bs b) 0 := by
  have h8 := lastRd_lt (bs b) 0
  refine lastRd_unique _ 0 _ h8 (fun t ht => ?_) ?_
  · have h1 := lastRd_ge (bs b) 0 t ht
    by_contra hc
    exact absurd ((bs_shB_lt c b (0 + t) (by omega)).1 (not_le.1 hc)) (not_lt.2 h1)
  · rcases lastRd_hit (bs b) 0 with h | h
    · exact Or.inl ((bs_shB_lt c b _ (by omega)).2 h)
    · exact Or.inr h.1

theorem fbB_shB (c : Zq) (b : Blk) : fbB (shB c b) ↔ fbB b := by
  unfold fbB shB
  refine forall_congr' fun t => ?_
  rw [← not_lt, ← not_lt, shW_lt]

theorem capB_shB (c : Zq) (b : Blk) (h : ¬ fbB b) : capB (shB c b) = capB b + c := by
  have h8 := lastRd_lt (bs b) 0
  have hit : bs b (lastRd (bs b) 0) < q := by
    rcases lastRd_hit (bs b) 0 with h1 | h1
    · simpa using h1
    · refine absurd (fun t : Fin 8 => ?_) h
      have h2 := h1.2 t.val t.isLt
      simpa [bs] using h2
  unfold capB
  rw [lastRd_shB]
  simp only [bs, dite_eq_left h8, shB] at hit ⊢
  exact shW_cast c _ hit

/-- A map whose fibres are carried onto one another by injections is balanced. -/
theorem bal_of_transitive {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (φ : α → β)
    (h : ∀ y y', ∃ e : α → α, Function.Injective e ∧ ∀ x, φ x = y → φ (e x) = y') : Bal φ := by
  have hle : ∀ y y', #(univ.filter fun x => φ x = y) ≤ #(univ.filter fun x => φ x = y') := by
    intro y y'
    obtain ⟨e, he, hm⟩ := h y y'
    refine Finset.card_le_card_of_injOn e (fun x hx => ?_) he.injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hm x hx
  obtain ⟨x0⟩ := ‹Nonempty α›
  exact ⟨#(univ.filter fun x => φ x = φ x0), card_pos.2 ⟨x0, by simp⟩,
    fun y => le_antisymm (hle _ _) (hle _ _)⟩

/-- **The sampler without the cap, completed by a uniform fallback value, is exactly uniform on
`Z_q`.** This is the offset law of model M\*. -/
theorem samp_bal : Bal (fun p : Zq × Blk => (sampB p.2).getD p.1) := by
  refine bal_of_transitive _ fun y y' => ⟨fun p => (p.1 + (y' - y), shB (y' - y) p.2), ?_, ?_⟩
  · rintro ⟨z, b⟩ ⟨z', b'⟩ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (add_right_cancel h.1) (funext fun t => ?_)
    exact shW_inj (y' - y) (congrFun h.2 t)
  · rintro ⟨z, b⟩ hx
    simp only at hx ⊢
    unfold sampB at hx ⊢
    by_cases hf : fbB b
    · rw [ite_eq_left ((fbB_shB _ b).2 hf)]
      rw [ite_eq_left hf] at hx
      simp only [Option.getD_none] at hx ⊢
      rw [hx]
      ring
    · rw [ite_eq_right (fun hc => hf ((fbB_shB _ b).1 hc))]
      rw [ite_eq_right hf] at hx
      simp only [Option.getD_some] at hx ⊢
      rw [capB_shB _ b hf, hx]
      ring

/-! ### One chunk -/

/-- A stream as a sequence of natural numbers. -/
def sext {P : ℕ} (s : Chunk P) : ℕ → ℕ := fun n => if h : n < 8 * P then (s ⟨n, h⟩).val else 0

/-- The word at which element `p` starts. -/
def start (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => start s p + (lastRd s (start s p) + 1)

/-- **The `Z_q` sampler of E0 on one chunk.** -/
def seqCap {P : ℕ} (s : Chunk P) (p : Fin P) : Zq :=
  ((sext s (start (sext s) p.val + lastRd (sext s) (start (sext s) p.val)) : ℕ) : Zq)

/-- Slot `r = 8p + t` of the block layout holds a word that element `p` reads. -/
def rd (s : ℕ → ℕ) (r : ℕ) : Prop := r % 8 ≤ lastRd s (start s (r / 8))

/-- The stream position that slot `r` of the block layout takes its word from: read words in
their order from the start, the other slots from the end. -/
def keyS (P : ℕ) (s : ℕ → ℕ) (r : ℕ) : ℕ :=
  if rd s r then Nat.count (rd s) r else (8 * P - 1) - Nat.count (fun r' => ¬ rd s r') r

def sget {P : ℕ} (s : Chunk P) (n : ℕ) : Word :=
  if h : n < 8 * P then s ⟨n, h⟩ else ⟨0, by norm_num⟩

/-- The blocks of a stream. -/
def seqBlocks {P : ℕ} (s : Chunk P) (p : Fin P) : Blk :=
  fun t => sget s (keyS P (sext s) (8 * p.val + t.val))

theorem sget_val {P : ℕ} (s : Chunk P) (n : ℕ) : (sget s n).val = sext s n := by
  unfold sget sext
  split_ifs <;> rfl

theorem rd_iff (s : ℕ → ℕ) (p t : ℕ) (ht : t < 8) :
    rd s (8 * p + t) ↔ t ≤ lastRd s (start s p) := by
  have h1 : (8 * p + t) % 8 = t := by omega
  have h2 : (8 * p + t) / 8 = p := by omega
  unfold rd
  rw [h1, h2]

theorem count_rd (s : ℕ → ℕ) (p : ℕ) : ∀ t, t ≤ 8 →
    Nat.count (rd s) (8 * p + t) = start s p + min t (lastRd s (start s p) + 1) := by
  induction p with
  | zero =>
    intro t
    induction t with
    | zero => intro _; simp [start]
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have h8 := lastRd_lt s (start s 0)
      rw [show 8 * 0 + (t + 1) = 8 * 0 + t + 1 from rfl, Nat.count_succ, h]
      by_cases hr : rd s (8 * 0 + t)
      · rw [ite_eq_left hr]
        have := (rd_iff s 0 t (by omega)).1 hr
        simp only [Nat.min_def]
        split_ifs <;> omega
      · rw [ite_eq_right hr]
        have := mt (rd_iff s 0 t (by omega)).2 hr
        simp only [Nat.min_def]
        split_ifs <;> omega
  | succ p ihp =>
    intro t
    induction t with
    | zero =>
      intro _
      have h := ihp 8 le_rfl
      have h8 := lastRd_lt s (start s p)
      rw [show 8 * (p + 1) + 0 = 8 * p + 8 by ring, h]
      simp only [start, Nat.min_def]
      split_ifs <;> omega
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have h8 := lastRd_lt s (start s (p + 1))
      rw [show 8 * (p + 1) + (t + 1) = 8 * (p + 1) + t + 1 from rfl, Nat.count_succ, h]
      by_cases hr : rd s (8 * (p + 1) + t)
      · rw [ite_eq_left hr]
        have := (rd_iff s (p + 1) t (by omega)).1 hr
        simp only [Nat.min_def]
        split_ifs <;> omega
      · rw [ite_eq_right hr]
        have := mt (rd_iff s (p + 1) t (by omega)).2 hr
        simp only [Nat.min_def]
        split_ifs <;> omega

theorem keyS_read (P : ℕ) (s : ℕ → ℕ) (p t : ℕ) (ht : t ≤ lastRd s (start s p)) :
    keyS P s (8 * p + t) = start s p + t := by
  have h8 := lastRd_lt s (start s p)
  unfold keyS
  rw [ite_eq_left ((rd_iff s p t (by omega)).2 ht), count_rd s p t (by omega)]
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem bs_seqBlocks {P : ℕ} (s : Chunk P) (p : Fin P) (t : ℕ)
    (ht : t ≤ lastRd (sext s) (start (sext s) p.val)) :
    bs (seqBlocks s p) t = sext s (start (sext s) p.val + t) := by
  have h8 := lastRd_lt (sext s) (start (sext s) p.val)
  simp only [bs, dite_eq_left (show t < 8 by omega), seqBlocks, sget_val]
  rw [keyS_read _ _ _ _ ht]

theorem lastRd_seqBlocks {P : ℕ} (s : Chunk P) (p : Fin P) :
    lastRd (bs (seqBlocks s p)) 0 = lastRd (sext s) (start (sext s) p.val) := by
  have h8 := lastRd_lt (sext s) (start (sext s) p.val)
  refine lastRd_unique _ 0 _ h8 (fun t ht => ?_) ?_
  · rw [Nat.zero_add, bs_seqBlocks s p t (by omega)]
    exact lastRd_ge _ _ t ht
  · rw [Nat.zero_add, bs_seqBlocks s p _ le_rfl]
    rcases lastRd_hit (sext s) (start (sext s) p.val) with h | h
    · exact Or.inl h
    · exact Or.inr h.1

/-- **The E0 sampler on a chunk is the block sampler on the blocks of the chunk.** -/
theorem seqCap_eq {P : ℕ} (s : Chunk P) (p : Fin P) : seqCap s p = capB (seqBlocks s p) := by
  unfold capB seqCap
  rw [lastRd_seqBlocks, bs_seqBlocks s p _ le_rfl]

/-! ### The blocks of a uniform stream are uniform -/

theorem count_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (n : ℕ) (h : ∀ k, k < n → (P k ↔ Q k)) :
    Nat.count P n = Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih fun k hk => h k (by omega)]
    by_cases hp : P n
    · rw [ite_eq_left hp, ite_eq_left ((h n (by omega)).1 hp)]
    · rw [ite_eq_right hp, ite_eq_right fun hq => hp ((h n (by omega)).2 hq)]

theorem count_add_count_not (P : ℕ → Prop) [DecidablePred P] [DecidablePred fun k => ¬ P k]
    (n : ℕ) :
    Nat.count P n + Nat.count (fun k => ¬ P k) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : P n
    · rw [ite_eq_left hp, ite_eq_right (not_not.2 hp)]
      omega
    · rw [ite_eq_right hp, ite_eq_left hp]
      omega

/-- Slot `r` is read, in terms of the words of the block layout `v`: the earlier words of its
block are all at least `q`. -/
def rdB (v : ℕ → ℕ) (r : ℕ) : Prop := ∀ t', t' < r % 8 → q ≤ v (8 * (r / 8) + t')

/-- `keyS` in terms of the words of the block layout. -/
def keyB (P : ℕ) (v : ℕ → ℕ) (r : ℕ) : ℕ :=
  if rdB v r then Nat.count (rdB v) r else (8 * P - 1) - Nat.count (fun r' => ¬ rdB v r') r

theorem keyB_congr (P : ℕ) (v v' : ℕ → ℕ) (r : ℕ) (h : ∀ r', r' < r → v r' = v' r') :
    keyB P v r = keyB P v' r := by
  have h1 : ∀ r', r' ≤ r → (rdB v r' ↔ rdB v' r') := by
    intro r' hr'
    unfold rdB
    refine forall_congr' fun t' => forall_congr' fun ht' => ?_
    rw [h (8 * (r' / 8) + t') (by omega)]
  unfold keyB
  rw [count_congr r fun k hk => h1 k (by omega),
    count_congr (P := fun r' => ¬ rdB v r') (Q := fun r' => ¬ rdB v' r') r fun k hk =>
      not_congr (h1 k (by omega))]
  by_cases hr : rdB v r
  · rw [ite_eq_left hr, ite_eq_left ((h1 r le_rfl).1 hr)]
  · rw [ite_eq_right hr, ite_eq_right fun hc => hr ((h1 r le_rfl).2 hc)]

theorem keyB_lt (P : ℕ) (v : ℕ → ℕ) (r : ℕ) (hr : r < 8 * P) : keyB P v r < 8 * P := by
  unfold keyB
  split_ifs
  · exact lt_of_le_of_lt (Nat.count_le _) hr
  · omega

theorem keyB_ne (P : ℕ) (v : ℕ → ℕ) (r r' : ℕ) (hlt : r < r') (hr' : r' < 8 * P) :
    keyB P v r ≠ keyB P v r' := by
  have a1 := count_add_count_not (rdB v) r
  have a2 := count_add_count_not (rdB v) r'
  have m1 : Nat.count (rdB v) r ≤ Nat.count (rdB v) r' := Nat.count_monotone _ hlt.le
  have m2 : Nat.count (fun k => ¬ rdB v k) r ≤ Nat.count (fun k => ¬ rdB v k) r' :=
    Nat.count_monotone _ hlt.le
  unfold keyB
  by_cases h : rdB v r
  · have s1 : Nat.count (rdB v) r < Nat.count (rdB v) r' := Nat.count_strict_mono h hlt
    rw [ite_eq_left h]
    split_ifs <;> omega
  · have s1 : Nat.count (fun k => ¬ rdB v k) r < Nat.count (fun k => ¬ rdB v k) r' :=
      Nat.count_strict_mono (p := fun k => ¬ rdB v k) h hlt
    rw [ite_eq_right h]
    split_ifs <;> omega

/-- A family of blocks as the sequence of the words of the block layout. -/
def wext {P : ℕ} (w : Fin P × Fin 8 → Word) : ℕ → ℕ := fun r =>
  if h : r < 8 * P then (w (⟨r / 8, by omega⟩, ⟨r % 8, Nat.mod_lt _ (by norm_num)⟩)).val else 0

theorem wext_blocks {P : ℕ} (s : Chunk P) (p t : ℕ) (hp : p < P) (ht : t < 8) :
    wext (fun i => seqBlocks s i.1 i.2) (8 * p + t) = sext s (keyS P (sext s) (8 * p + t)) := by
  have h1 : (8 * p + t) % 8 = t := by omega
  have h2 : (8 * p + t) / 8 = p := by omega
  simp only [wext, dite_eq_left (show 8 * p + t < 8 * P by omega), seqBlocks, sget_val]
  rw [h1, h2]

theorem rdB_blocks {P : ℕ} (s : Chunk P) (r : ℕ) (hr : r < 8 * P) :
    rdB (wext fun i => seqBlocks s i.1 i.2) r ↔ rd (sext s) r := by
  have e : r = 8 * (r / 8) + r % 8 := by omega
  have hp : r / 8 < P := by omega
  have ht : r % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h8 := lastRd_lt (sext s) (start (sext s) (r / 8))
  unfold rdB rd
  constructor
  · intro h
    by_contra hc
    have hL : lastRd (sext s) (start (sext s) (r / 8)) < r % 8 := not_le.1 hc
    have h1 := h _ hL
    rw [wext_blocks s _ _ hp (by omega), keyS_read _ _ _ _ le_rfl] at h1
    rcases lastRd_hit (sext s) (start (sext s) (r / 8)) with h2 | h2
    · omega
    · omega
  · intro h t' ht'
    rw [wext_blocks s _ _ hp (by omega), keyS_read _ _ _ _ (by omega)]
    exact lastRd_ge _ _ t' (by omega)

theorem keyB_blocks {P : ℕ} (s : Chunk P) (r : ℕ) (hr : r < 8 * P) :
    keyB P (wext fun i => seqBlocks s i.1 i.2) r = keyS P (sext s) r := by
  unfold keyB keyS
  rw [count_congr r fun k hk => rdB_blocks s k (by omega),
    count_congr (P := fun r' => ¬ rdB (wext fun i => seqBlocks s i.1 i.2) r')
      (Q := fun r' => ¬ rd (sext s) r') r fun k hk => not_congr (rdB_blocks s k (by omega))]
  by_cases h : rd (sext s) r
  · rw [ite_eq_left h, ite_eq_left ((rdB_blocks s r hr).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun hc => h ((rdB_blocks s r hr).1 hc)]

theorem eq_one_of_mul_eq {f X : ℕ} (hX : 0 < X) (h : f * X = X) : f = 1 :=
  Nat.eq_of_mul_eq_mul_right hX (h.trans (one_mul X).symm)

/-- **The blocks of a stream are a bijective rearrangement of its words.** So a uniform stream
gives 4,096 independent uniform blocks. -/
theorem seqBlocks_bal (P : ℕ) : Bal (seqBlocks (P := P)) := by
  let R : Chunk P → (Fin P × Fin 8 → Word) := fun s i => seqBlocks s i.1 i.2
  let k : Fin P × Fin 8 → (Fin P × Fin 8 → Word) → Fin (8 * P) := fun i w =>
    ⟨keyB P (wext w) (8 * i.1.val + i.2.val) % (8 * P),
      Nat.mod_lt _ (by have := i.1.isLt; omega)⟩
  have hR : ∀ s i, R s i = s (k i (R s)) := by
    intro s i
    have hr : 8 * i.1.val + i.2.val < 8 * P := by omega
    have hk := keyB_blocks s _ hr
    have hlt := keyB_lt P (wext (R s)) _ hr
    show sget s (keyS P (sext s) (8 * i.1.val + i.2.val)) = s (k i (R s))
    rw [← hk]
    unfold sget
    rw [dite_eq_left hlt]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
  have hk : ∀ i w w', (∀ j : Fin P × Fin 8,
      8 * j.1.val + j.2.val < 8 * i.1.val + i.2.val → w j = w' j) → k i w = k i w' := by
    intro i w w' h
    refine Fin.ext ?_
    show keyB P (wext w) _ % (8 * P) = keyB P (wext w') _ % (8 * P)
    rw [keyB_congr P (wext w) (wext w') _ fun r' hr' => ?_]
    have hr : r' < 8 * P := by omega
    simp only [wext, dite_eq_left hr]
    rw [h _ (by simp only; omega)]
  have hw : ∀ w, Function.Injective fun i => k i w := by
    intro w i j hij
    have hi : 8 * i.1.val + i.2.val < 8 * P := by omega
    have hj : 8 * j.1.val + j.2.val < 8 * P := by omega
    have h1 : keyB P (wext w) (8 * i.1.val + i.2.val) = keyB P (wext w) (8 * j.1.val + j.2.val) := by
      have h2 := congrArg Fin.val hij
      simp only [k] at h2
      rwa [Nat.mod_eq_of_lt (keyB_lt _ _ _ hi), Nat.mod_eq_of_lt (keyB_lt _ _ _ hj)] at h2
    have h3 : 8 * i.1.val + i.2.val = 8 * j.1.val + j.2.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact keyB_ne _ _ _ _ h hj h1
      · exact keyB_ne _ _ _ _ h hi h1.symm
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hRb : Bal R := ⟨1, one_pos, fun w => by
    have h := fibre_adaptive R k (fun i => 8 * i.1.val + i.2.val) hR hk w (hw w)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm P 8] at h
    have hpos : 0 < ((2 : ℕ) ^ 32) ^ (8 * P) := by positivity
    convert eq_one_of_mul_eq hpos h⟩
  exact (bal_equiv (Equiv.curry (Fin P) (Fin 8) Word)).comp hRb

end Samp

