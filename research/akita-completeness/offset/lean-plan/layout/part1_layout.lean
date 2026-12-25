noncomputable section

namespace AkitaOffset

namespace C1

/-! ## The layout of the protocol (`soundness-final.md` E0, E1, E6)

`E_C1 W : Enc 19262976` is the layout of P_256 at C1. What the specification fixes is written
out: the sites and their lengths (E1 table), the tags and the chunk addressing (E0), the keys
and their order (E1), and the place of the fold-0 nonce in the absorbed prefix (E6, K4). What it
leaves open, or fixes only through the code, is a field of `Wire`. -/

/-- The E1 table: the number of `Z_q` offsets of the site with level tag `l` and object `o`
(t 2, F1 3, F2 4, e 5, H1 6, H2 7). A pair that is not a site has length 0. -/
def slenN : ℕ → ℕ → ℕ
  | 0, 5 => 262144
  | 0, 6 => 256
  | 0, 7 => 128
  | 1, 2 => 225280
  | 1, 3 => 1024
  | 1, 4 => 128
  | 1, 5 => 56320
  | 1, 6 => 256
  | 1, 7 => 128
  | 2, 2 => 38400
  | 2, 3 => 256
  | 2, 4 => 128
  | 2, 5 => 3840
  | 2, 6 => 256
  | 2, 7 => 128
  | 3, 2 => 12288
  | 3, 3 => 256
  | 3, 4 => 128
  | 3, 5 => 1536
  | 3, 6 => 256
  | 3, 7 => 128
  | 4, 2 => 7168
  | 4, 5 => 1024
  | 5, 2 => 7168
  | 5, 5 => 896
  | _, _ => 0

def slen (l : Fin 6) (o : Fin 8) : ℕ := slenN l.val o.val

theorem slen_le : ∀ (l : Fin 6) (o : Fin 8), slen l o ≤ 262144 := by decide

/-- 619,520 inner offsets per verification (E1). -/
theorem slen_total : ∑ l : Fin 6, ∑ o : Fin 8, slen l o = 619520 := by decide

/-- The sites of key `E_0` hold the 262,528 offsets of `Pre`. -/
theorem slen_root : ∑ o : Fin 8, slen 0 o = 262528 := by decide

/-- The sites of the keys of one root phase hold the 356,992 offsets of `PhIx`. -/
theorem slen_phase : ∑ l : Fin 5, ∑ o : Fin 8, slen l.succ o = 356992 := by decide

/-- 168 `Z_q` chunks per verification; with the 60 window chunks of `o^(2)` to `o^(5)` these are
the 228 SHAKE256 calls of E1. -/
theorem chunks_total : ∑ l : Fin 6, ∑ o : Fin 8, (slen l o + 4095) / 4096 = 168 := by decide

/-- A site coordinate: level tag, object, coordinate inside the site. -/
abbrev Adr : Type := Fin 6 × Fin 8 × ℕ

/-- The coordinate exists in the E1 table. -/
def Good (a : Adr) : Prop := a.2.2 < slen a.1 a.2.1

/-- Key `E_0`: `u_e`, `u_H1`, `u_H2`. -/
def flat0 (j : Fin 262528) : Adr :=
  if j.val < 262144 then (0, 5, j.val)
  else if j.val < 262400 then (0, 6, j.val - 262144)
  else (0, 7, j.val - 262400)

/-- `Φ_1`: key `T_1` (`u_t`, `u_F1`, `u_F2`), then key `E_1` (`u_e`, `u_H1`, `u_H2`). -/
def flat1 (j : Fin 283136) : Adr :=
  if j.val < 225280 then (1, 2, j.val)
  else if j.val < 226304 then (1, 3, j.val - 225280)
  else if j.val < 226432 then (1, 4, j.val - 226304)
  else if j.val < 282752 then (1, 5, j.val - 226432)
  else if j.val < 283008 then (1, 6, j.val - 282752)
  else (1, 7, j.val - 283008)

/-- The offsets of one key from `Φ_2` on: ring element `r`, coefficient `j` is coordinate
`128 r + j` of the first object; the scalars fill the second object (256) and then the third. -/
def offsAdr (l : Fin 6) (o1 o2 o3 : Fin 8) {n nB : ℕ} : OffsIx n nB → Adr
  | .inl p => (l, o1, 128 * p.1.val + p.2.val)
  | .inr b => if b.val < 256 then (l, o2, b.val) else (l, o3, b.val - 256)

/-- Key `T_l` (objects 2, 3, 4), then key `E_l` (objects 5, 6, 7), both with level tag `l`. -/
def pairAdr (l : Fin 6) {nT nB nE nB' : ℕ} : PairIx nT nB nE nB' → Adr
  | .inl i => offsAdr l 2 3 4 i
  | .inr i => offsAdr l 5 6 7 i

def phAdr : PhIx → Adr
  | .inl j => flat1 j
  | .inr (.inl i) => pairAdr 2 i
  | .inr (.inr (.inl i)) => pairAdr 3 i
  | .inr (.inr (.inr (.inl i))) => pairAdr 4 i
  | .inr (.inr (.inr (.inr i))) => pairAdr 5 i

/-- The level of the stage whose `Φ` holds an offset of a root phase. -/
def lv : PhIx → Fin 6
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr (.inl _))) => 4
  | .inr (.inr (.inr (.inr _))) => 5

/-- The root phase (`none` for `Y_0`) and the canonical site coordinate of an offset of the
ideal model. -/
def adr : OffIx → Option (Fin 256) × Adr
  | .inl j => (none, flat0 j)
  | .inr p => (some p.1, phAdr p.2)

theorem flat0_lev (j : Fin 262528) : (flat0 j).1 = 0 := by
  unfold flat0
  split_ifs <;> rfl

theorem flat0_good (j : Fin 262528) : Good (flat0 j) := by
  have := j.isLt
  unfold flat0
  split_ifs
  · show j.val < 262144
    omega
  · show j.val - 262144 < 256
    omega
  · show j.val - 262400 < 128
    omega

theorem flat0_inj : Function.Injective flat0 := by
  intro a b h
  unfold flat0 at h
  split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, hk⟩ := Prod.mk.inj h2 <;>
    exact Fin.ext (by omega)

theorem flat1_lev (j : Fin 283136) : (flat1 j).1 = 1 := by
  unfold flat1
  split_ifs <;> rfl

theorem flat1_good (j : Fin 283136) : Good (flat1 j) := by
  have := j.isLt
  unfold flat1
  split_ifs
  · show j.val < 225280
    omega
  · show j.val - 225280 < 1024
    omega
  · show j.val - 226304 < 128
    omega
  · show j.val - 226432 < 56320
    omega
  · show j.val - 282752 < 256
    omega
  · show j.val - 283008 < 128
    omega

theorem flat1_inj : Function.Injective flat1 := by
  intro a b h
  unfold flat1 at h
  split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, hk⟩ := Prod.mk.inj h2 <;>
    exact Fin.ext (by omega)

section Offs

variable (l : Fin 6) (o1 o2 o3 : Fin 8) {n nB : ℕ}

theorem offsAdr_inr (b : Fin nB) :
    offsAdr l o1 o2 o3 (Sum.inr b : OffsIx n nB)
      = if b.val < 256 then (l, o2, b.val) else (l, o3, b.val - 256) := rfl

theorem offsAdr_lev (i : OffsIx n nB) : (offsAdr l o1 o2 o3 i).1 = l := by
  rcases i with p | b
  · rfl
  · rw [offsAdr_inr]
    split_ifs <;> rfl

theorem offsAdr_obj (i : OffsIx n nB) :
    (offsAdr l o1 o2 o3 i).2.1 = o1 ∨ (offsAdr l o1 o2 o3 i).2.1 = o2
      ∨ (offsAdr l o1 o2 o3 i).2.1 = o3 := by
  rcases i with p | b
  · exact Or.inl rfl
  · rw [offsAdr_inr]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem offsAdr_good (h1 : 128 * n ≤ slen l o1) (h2 : min nB 256 ≤ slen l o2)
    (h3 : nB - 256 ≤ slen l o3) (i : OffsIx n nB) : Good (offsAdr l o1 o2 o3 i) := by
  rcases i with ⟨r, j⟩ | b
  · show 128 * r.val + j.val < slen l o1
    have := r.isLt
    have := j.isLt
    omega
  · have := b.isLt
    rw [offsAdr_inr]
    split_ifs
    · show b.val < slen l o2
      omega
    · show b.val - 256 < slen l o3
      omega

theorem offsAdr_inj (h12 : o1 ≠ o2) (h13 : o1 ≠ o3) (h23 : o2 ≠ o3) :
    Function.Injective (offsAdr l o1 o2 o3 : OffsIx n nB → Adr) := by
  rintro (⟨r, j⟩ | b) (⟨r', j'⟩ | b') h
  · obtain ⟨-, h2⟩ := Prod.mk.inj h
    obtain ⟨-, hk⟩ := Prod.mk.inj h2
    have := j.isLt
    have := j'.isLt
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exfalso
    rw [offsAdr_inr] at h
    split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, -⟩ := Prod.mk.inj h2
    · exact h12 ho
    · exact h13 ho
  · exfalso
    rw [offsAdr_inr] at h
    split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, -⟩ := Prod.mk.inj h2
    · exact h12 ho.symm
    · exact h13 ho.symm
  · rw [offsAdr_inr, offsAdr_inr] at h
    split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, hk⟩ := Prod.mk.inj h2
    · exact congrArg Sum.inr (Fin.ext hk)
    · exact absurd ho h23
    · exact absurd ho.symm h23
    · exact congrArg Sum.inr (Fin.ext (by omega))

end Offs

section Pair

variable (l : Fin 6) {nT nB nE nB' : ℕ}

theorem pairAdr_lev (i : PairIx nT nB nE nB') : (pairAdr l i).1 = l := by
  rcases i with a | a <;> exact offsAdr_lev _ _ _ _ a

theorem pairAdr_inj : Function.Injective (pairAdr l : PairIx nT nB nE nB' → Adr) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (offsAdr_inj l 2 3 4 (by decide) (by decide) (by decide) h)
  · exfalso
    have e : (offsAdr l 2 3 4 a).2.1 = (offsAdr l 5 6 7 b).2.1 := congrArg (fun t : Adr => t.2.1) h
    rcases offsAdr_obj l 2 3 4 a with h1 | h1 | h1 <;>
      rcases offsAdr_obj l 5 6 7 b with h2 | h2 | h2 <;>
      · rw [h1, h2] at e
        exact absurd e (by decide)
  · exfalso
    have e : (offsAdr l 5 6 7 a).2.1 = (offsAdr l 2 3 4 b).2.1 := congrArg (fun t : Adr => t.2.1) h
    rcases offsAdr_obj l 5 6 7 a with h1 | h1 | h1 <;>
      rcases offsAdr_obj l 2 3 4 b with h2 | h2 | h2 <;>
      · rw [h1, h2] at e
        exact absurd e (by decide)
  · exact congrArg Sum.inr (offsAdr_inj l 5 6 7 (by decide) (by decide) (by decide) h)

end Pair

theorem phAdr_lev (i : PhIx) : (phAdr i).1 = lv i := by
  rcases i with a | a | a | a | a
  · exact flat1_lev a
  · exact pairAdr_lev 2 a
  · exact pairAdr_lev 3 a
  · exact pairAdr_lev 4 a
  · exact pairAdr_lev 5 a

theorem lv_ne_zero (i : PhIx) : lv i ≠ 0 := by
  rcases i with a | a | a | a | a <;> simp [lv]

theorem phAdr_good (i : PhIx) : Good (phAdr i) := by
  rcases i with a | (a | a) | (a | a) | (a | a) | (a | a)
  · exact flat1_good a
  all_goals exact offsAdr_good _ _ _ _ (by decide) (by decide) (by decide) a

theorem phAdr_inj : Function.Injective phAdr := by
  rintro (a | a | a | a | a) (b | b | b | b | b) h
  all_goals first
    | exact congrArg Sum.inl (flat1_inj h)
    | exact congrArg (fun t => Sum.inr (Sum.inl t)) (pairAdr_inj 2 h)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (pairAdr_inj 3 h)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) (pairAdr_inj 4 h)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) (pairAdr_inj 5 h)
    | (exfalso
       have e := congrArg Prod.fst h
       rw [phAdr_lev, phAdr_lev] at e
       simp [lv] at e)

theorem adr_good (i : OffIx) : Good (adr i).2 := by
  rcases i with j | ⟨n, i⟩
  · exact flat0_good j
  · exact phAdr_good i

/-- Only the sites of key `E_0` belong to `Y_0`; every other site belongs to a root phase. -/
theorem adr_root (i : OffIx) : (adr i).1 = none ↔ (adr i).2.1 = 0 := by
  rcases i with j | ⟨n, i⟩
  · exact ⟨fun _ => flat0_lev j, fun _ => rfl⟩
  · constructor
    · intro h
      exact absurd h (Option.some_ne_none n)
    · intro h
      have h' : (phAdr i).1 = 0 := h
      rw [phAdr_lev] at h'
      exact absurd h' (lv_ne_zero i)

/-- Distinct offsets of the ideal model are distinct site coordinates. -/
theorem adr_inj : Function.Injective adr := by
  rintro (j | ⟨n, i⟩) (j' | ⟨n', i'⟩) h
  · obtain ⟨-, h2⟩ := Prod.mk.inj h
    exact congrArg Sum.inl (flat0_inj h2)
  · exact absurd (Prod.mk.inj h).1 (Option.some_ne_none n').symm
  · exact absurd (Prod.mk.inj h).1 (Option.some_ne_none n)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    cases Option.some.inj h1
    cases phAdr_inj h2
    rfl

/-- The site coordinates of one run of P_256: those of the sites of `E_0`, once, and those of
the sites of levels 1 to 5, once per root phase. -/
def coords : Finset (Σ _ : Option (Fin 256) × Fin 6 × Fin 8, ℕ) :=
  (univ.filter fun s : Option (Fin 256) × Fin 6 × Fin 8 => s.1 = none ↔ s.2.1 = 0).sigma
    fun s => range (slen s.2.1 s.2.2)

theorem sum_root :
    ∑ y : Fin 6 × Fin 8, (if ((none : Option (Fin 256)) = none ↔ y.1 = 0) then slen y.1 y.2 else 0)
      = 262528 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, slen, slenN]

theorem sum_phase (n : Fin 256) :
    ∑ y : Fin 6 × Fin 8, (if (some n = none ↔ y.1 = 0) then slen y.1 y.2 else 0) = 356992 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, slen, slenN]

/-- The run has as many site coordinates as the ideal model has `Z_q` offsets: `D`. -/
theorem card_coords : #coords = 91652480 := by
  unfold coords
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option, sum_root]
  simp only [sum_phase]
  simp

def adrS (i : OffIx) : Σ _ : Option (Fin 256) × Fin 6 × Fin 8, ℕ :=
  ⟨((adr i).1, (adr i).2.1, (adr i).2.2.1), (adr i).2.2.2⟩

theorem adrS_inj : Function.Injective adrS := by
  intro i i' h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨hp, h3⟩ := Prod.mk.inj h1
  obtain ⟨hl, ho⟩ := Prod.mk.inj h3
  exact adr_inj (Prod.ext hp (Prod.ext hl (Prod.ext ho (eq_of_heq h2))))

/-- **Every coordinate of every site of the E1 table is an offset of the ideal model**, in
`Y_0` for the sites of `E_0` and in each root phase for the others. With `adr_inj`, the offsets
of the ideal model are exactly the site coordinates of the run. -/
theorem adr_surj (p : Option (Fin 256)) (l : Fin 6) (o : Fin 8) (k : ℕ) (hk : k < slen l o)
    (hp : p = none ↔ l = 0) : ∃ i, adr i = (p, l, o, k) := by
  have key := Finset.surj_on_of_inj_on_of_card_le (s := (univ : Finset OffIx)) (t := coords)
    (fun i _ => adrS i)
    (fun i _ => by
      unfold coords
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨adr_root i, adr_good i⟩)
    (fun _ _ _ _ h => adrS_inj h)
    (by rw [card_coords, Finset.card_univ, card_offIx])
  obtain ⟨i, -, hi⟩ := key ⟨(p, l, o), k⟩ (by
    unfold coords
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨hp, hk⟩)
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hi
  obtain ⟨hp', h3⟩ := Prod.mk.inj h1
  obtain ⟨hl, ho⟩ := Prod.mk.inj h3
  exact ⟨i, (Prod.ext hp' (Prod.ext hl (Prod.ext ho (eq_of_heq h2)))).symm⟩

/-- The order of the keys of one transcript (E1): `E_0` is 0, `T_l = F_{l−1}` is `2l − 1` and
`E_l` is `2l`. Objects 2 to 4 are keyed at `T_l` and objects 5 to 7 at `E_l`. -/
def rk (l : Fin 6) (o : Fin 8) : ℕ := if o.val ≤ 4 then 2 * l.val - 1 else 2 * l.val

theorem rk_lt (l : Fin 6) (o : Fin 8) : rk l o < 11 := by
  have := l.isLt
  unfold rk
  split_ifs <;> omega

theorem rk_pos (l : Fin 6) (o : Fin 8) (hl : l ≠ 0) : 1 ≤ rk l o := by
  have : l.val ≠ 0 := fun e => hl (Fin.ext e)
  unfold rk
  split_ifs <;> omega

/-- The rank of the key of an offset. -/
def rkI (i : OffIx) : ℕ := rk (adr i).2.1 (adr i).2.2.1

/-- The offsets that exist before the key of rank `r` of the transcript of root phase `p`
(`none`: of `Y_0`): those of `Y_0` and of that phase whose key has rank below `r`. The others
are set to 0. -/
def past (p : Option (Fin 256)) (r : ℕ) (v : OffIx → Zq) : OffIx → Zq := fun i =>
  if ((adr i).1 = none ∨ (adr i).1 = p) ∧ rkI i < r then v i else 0

theorem past_congr (p : Option (Fin 256)) {r r' : ℕ} (hr : r ≤ r') {v v' : OffIx → Zq}
    (h : ∀ i, rkI i < r' → v i = v' i) : past p r v = past p r v' := by
  funext i
  unfold past
  split_ifs with hc
  · exact h i (lt_of_lt_of_le hc.2 hr)
  · rfl

/-- The fold-0 attempt nonce of root phase `n` (E6): the nonce `n`, among the 4,096 that the
verifier accepts (E5). -/
def ph (n : Fin 256) : Fin 4096 := Fin.castLE (by norm_num) n

theorem ph_inj : Function.Injective ph := Fin.castLE_injective (by norm_num)

/-- The `H_off` inputs before validation: root phase (`none` for `Y_0`), level tag, object and
chunk index. The group field is 0 at C1 (E0). -/
abbrev HRaw : Type := Option (Fin 256) × Fin 6 × Fin 8 × Fin 64

/-- The chunk exists (E0: chunk `j` serves coordinates `4096 j` to `4096 j + 4095` of a site of
the E1 table), and the level-0 sites are exactly those of `Y_0`. -/
def IsInput (c : HRaw) : Prop :=
  4096 * c.2.2.2.val < slen c.2.1 c.2.2.1 ∧ (c.1 = none ↔ c.2.1 = 0)

/-- The `H_off` inputs of the `Z_q` offsets of one run of P_256: one per key, site and chunk. -/
abbrev HIn : Type := {c : HRaw // IsInput c}

/-- The label `ℓ_s ‖ LE32(j)`: level, object, group 0, chunk index (E0). -/
def lab (c : HIn) : OffLab :=
  (Fin.castLE (by norm_num) c.1.2.1, Fin.castLE (by norm_num) c.1.2.2.1, ⟨0, by norm_num⟩,
    Fin.castLE (by norm_num) c.1.2.2.2)

/-- What the specification leaves open or fixes only through the code. Every field is
quantified over in the theorems below.
* `Msg`: the absorbed form of one non-empty `absorb` call (E0, digest unit).
* `nonce`: the absorbed form of a fold attempt nonce. It is one `absorb` call (K4), and distinct
  nonces have distinct absorbed forms.
* `perm`: the linear coordinate order inside each inner-offset site, which is open
  (`soundness-final.md` 2.1): any rearrangement of the canonical order of `adr`.
* `head`: the absorbs before key `E_0` (creation absorbs, tags, schedule digest, statement).
* `y0`: the absorbs of `Y_0` after key `E_0` (`v_pub^(0)`). They may read the offsets of `E_0`.
* `body n r`: in root phase `n`, the absorbs after the key of rank `r − 1` (for `r = 1`, after
  the fold-0 nonce) up to the key of rank `r`. They may read the earlier offsets of the
  transcript. -/
structure Wire0 where
  Msg : Type
  [fMsg : Fintype Msg]
  [dMsg : DecidableEq Msg]
  nonce : Fin 4096 → Msg
  nonce_inj : Function.Injective nonce
  perm : (l : Fin 6) → (o : Fin 8) → Equiv.Perm (Fin (slen l o))
  head : Request → NonOff → List Msg
  y0 : Request → NonOff → (OffIx → Zq) → List Msg
  body : Fin 256 → ℕ → Request → NonOff → (OffIx → Zq) → List Msg

attribute [instance] Wire0.fMsg Wire0.dMsg

namespace Wire0

variable (W : Wire0)

/-- The coordinate of an offset inside its site, in the order `perm`. -/
def crd (i : OffIx) : ℕ := (W.perm (adr i).2.1 (adr i).2.2.1 ⟨(adr i).2.2.2, adr_good i⟩).val

theorem crd_lt (i : OffIx) : W.crd i < slen (adr i).2.1 (adr i).2.2.1 := Fin.isLt _

theorem perm_inj' (l l' : Fin 6) (o o' : Fin 8) (k k' : ℕ) (hk : k < slen l o)
    (hk' : k' < slen l' o') (hl : l = l') (ho : o = o')
    (h : (W.perm l o ⟨k, hk⟩).val = (W.perm l' o' ⟨k', hk'⟩).val) : k = k' := by
  subst hl
  subst ho
  exact congrArg Fin.val ((W.perm l o).injective (Fin.ext h))

/-- The `H_off` input of an offset: coordinate `i` of a site reads chunk `⌊i / 4096⌋` (E0). -/
def ch (i : OffIx) : HIn :=
  ⟨((adr i).1, (adr i).2.1, (adr i).2.2.1,
      ⟨W.crd i / 4096, by
        have := W.crd_lt i
        have := slen_le (adr i).2.1 (adr i).2.2.1
        omega⟩),
    ⟨by
      show 4096 * (W.crd i / 4096) < slen (adr i).2.1 (adr i).2.2.1
      have := W.crd_lt i
      omega, adr_root i⟩⟩

/-- The element of the chunk: `i mod 4096` (E0). -/
def pos (i : OffIx) : Fin 4096 := ⟨W.crd i % 4096, Nat.mod_lt _ (by norm_num)⟩

theorem crd_of (i : OffIx) (p : Option (Fin 256)) (l : Fin 6) (o : Fin 8) (k : ℕ)
    (hk : k < slen l o) (h : adr i = (p, l, o, k)) : W.crd i = (W.perm l o ⟨k, hk⟩).val := by
  have key : ∀ (t : Option (Fin 256) × Adr) (ht : Good t.2), t = (p, l, o, k) →
      (W.perm t.2.1 t.2.2.1 ⟨t.2.2.2, ht⟩).val = (W.perm l o ⟨k, hk⟩).val := by
    rintro _ ht rfl
    rfl
  exact key (adr i) (adr_good i) h

/-- **The inputs `HIn` are exactly the `H_off` inputs that the offsets read**: every chunk of
every site, in `Y_0` or in a root phase, serves an offset of the ideal model. -/
theorem ch_surj : Function.Surjective W.ch := by
  rintro ⟨⟨p, l, o, j⟩, hc⟩
  obtain ⟨k, hk⟩ := (W.perm l o).surjective ⟨4096 * j.val, hc.1⟩
  obtain ⟨i, hi⟩ := adr_surj p l o k.val k.isLt hc.2
  have hcrd : W.crd i = 4096 * j.val := by
    rw [W.crd_of i p l o k.val k.isLt hi]
    exact congrArg Fin.val hk
  refine ⟨i, Subtype.ext ?_⟩
  exact Prod.ext (congrArg (fun t => t.1) hi) (Prod.ext (congrArg (fun t => t.2.1) hi)
    (Prod.ext (congrArg (fun t => t.2.2.1) hi) (Fin.ext (by
      show W.crd i / 4096 = j.val
      omega))))

/-- The absorbs of root phase `n` after its fold-0 nonce, up to the key of rank `r`. -/
def tail (n : Fin 256) (x : Request) (a : NonOff) (v : OffIx → Zq) : ℕ → List W.Msg
  | 0 => []
  | r + 1 => tail n x a v r ++ W.body n (r + 1) x a (past (some n) (r + 1) v)

/-- The absorbed prefix at the key of rank `r` of the transcript of root phase `p`. The prefix
at `E_0` is `head`. In root phase `n` every later prefix is `Y_0`, then the fold-0 attempt
nonce `n` (E6: phase `n` runs the fold-0 attempt with nonce `n`; K4: the nonce is absorbed
before the proof of work and the key `F_0`), then the phase's own absorbs. -/
def preK (x : Request) (a : NonOff) (v : OffIx → Zq) : Option (Fin 256) → ℕ → List W.Msg
  | none, _ => W.head x a
  | some n, r => W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r)

/-- The absorbs of the transcript of root phase `n` up to its last `Z_q` key, `E_5`. -/
def full (n : Fin 256) (x : Request) (a : NonOff) (v : OffIx → Zq) : List W.Msg :=
  W.preK x a v (some n) 10

theorem addr_inj : Function.Injective fun i => (W.ch i, W.pos i) := by
  intro i i' h
  obtain ⟨hc, hp⟩ := Prod.mk.inj h
  have hc' : (W.ch i).val = (W.ch i').val := congrArg Subtype.val hc
  obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have hd : W.crd i / 4096 = W.crd i' / 4096 := congrArg Fin.val h6
  have hm : W.crd i % 4096 = W.crd i' % 4096 := congrArg Fin.val hp
  have hcrd : W.crd i = W.crd i' := by omega
  have hk := W.perm_inj' _ _ _ _ _ _ (adr_good i) (adr_good i') h3 h5 hcrd
  exact adr_inj (Prod.ext h1 (Prod.ext h3 (Prod.ext h5 hk)))

theorem tail_congr (n : Fin 256) (x : Request) (a : NonOff) {v v' : OffIx → Zq} :
    ∀ (r r' : ℕ), r ≤ r' → (∀ i, rkI i < r' → v i = v' i) →
      W.tail n x a v r = W.tail n x a v' r
  | 0, _, _, _ => rfl
  | r + 1, r', hr, h => by
    show W.tail n x a v r ++ W.body n (r + 1) x a (past (some n) (r + 1) v)
      = W.tail n x a v' r ++ W.body n (r + 1) x a (past (some n) (r + 1) v')
    rw [tail_congr n x a r r' (Nat.le_of_succ_le hr) h, past_congr (some n) hr h]

/-- A key prefix reads only the offsets of keys of smaller rank. -/
theorem preK_congr (x : Request) (a : NonOff) {v v' : OffIx → Zq} (p : Option (Fin 256))
    (r : ℕ) (hr : p ≠ none → 1 ≤ r) (h : ∀ i, rkI i < r → v i = v' i) :
    W.preK x a v p r = W.preK x a v' p r := by
  cases p with
  | none => rfl
  | some n =>
    show W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r)
      = W.head x a ++ (W.y0 x a (past none 1 v') ++ W.nonce (ph n) :: W.tail n x a v' r)
    rw [past_congr none (hr (Option.some_ne_none n)) h, W.tail_congr n x a r r le_rfl h]

theorem tail_prefix (n : Fin 256) (x : Request) (a : NonOff) (v : OffIx → Zq) {r r' : ℕ}
    (h : r ≤ r') : W.tail n x a v r <+: W.tail n x a v r' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- Every key prefix of a transcript is a prefix of the transcript. -/
theorem preK_prefix (x : Request) (a : NonOff) (v : OffIx → Zq) (p : Option (Fin 256)) (r : ℕ)
    (hr : r ≤ 10) : W.preK x a v p r <+: W.full (p.getD 0) x a v := by
  cases p with
  | none => exact List.prefix_append _ _
  | some n =>
    obtain ⟨t, ht⟩ := W.tail_prefix n x a v hr
    refine ⟨t, ?_⟩
    show (W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r)) ++ t
      = W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v 10)
    rw [← ht]
    simp

/-- Distinct `H_off` inputs differ in prefix or in label. Inputs with equal labels are the
same site and chunk in two root phases, and the prefixes of two root phases differ at the
fold-0 nonce. -/
theorem sep (x : Request) (a : NonOff) (v : OffIx → Zq) :
    Function.Injective fun c : HIn => (W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1), lab c) := by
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

end Wire0

/-- The layout data of the protocol with the one count that is read from the code:
`len_le` is `completeness-final.md` Lemma 1.2, steps 1 to 4. One transcript makes at most
2 + 75,163 + 7 + 73 = 75,245 `absorb` calls with non-empty input (creation absorbs,
prover messages, commits, public absorbs). -/
structure Wire extends Wire0 where
  len_le : ∀ n x a v, (toWire0.full n x a v).length ≤ 75245

namespace Wire

variable (W : Wire)

/-- **`completeness-final.md` Lemma 1.2 for the digest chains of the keys.** They make at most
256 · 75,246 = 19,262,976 `H_side` evaluations: per root phase, the creation evaluation and one
step per absorb of its transcript. -/
theorem count (x : Request) (a : NonOff) (v : OffIx → Zq) :
    #(prefixClosure (univ.image fun c : HIn => W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1)))
      ≤ 19262976 := by
  have hsub : prefixClosure (univ.image fun c : HIn => W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1))
      ⊆ (univ : Finset (Fin 256)).biUnion fun n => (W.full n x a v).inits.toFinset := by
    intro ρ
    rw [mem_prefixClosure, Finset.mem_biUnion]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      List.mem_toFinset, List.mem_inits]
    rintro ⟨c, hp⟩
    exact ⟨c.1.1.getD 0, hp.trans (W.toWire0.preK_prefix x a v _ _ (Nat.lt_succ_iff.1 (rk_lt _ _)))⟩
  calc #(prefixClosure (univ.image fun c : HIn => W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1)))
      ≤ #((univ : Finset (Fin 256)).biUnion fun n => (W.full n x a v).inits.toFinset) :=
        Finset.card_le_card hsub
    _ ≤ ∑ n : Fin 256, #((W.full n x a v).inits.toFinset) := Finset.card_biUnion_le
    _ ≤ ∑ _n : Fin 256, 75246 := Finset.sum_le_sum fun n _ => by
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_inits]
        exact Nat.succ_le_succ (W.len_le n x a v)
    _ = 19262976 := by simp

end Wire

/-- **The layout of the protocol.** -/
def E_C1 (W : Wire) : Enc 19262976 where
  C := HIn
  Msg := W.Msg
  ch := W.ch
  pos := W.pos
  lab := lab
  rank c := rk c.1.2.1 c.1.2.2.1
  depth := 11
  pre x a v c := W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1)
  addr_inj := W.addr_inj
  rank_lt _ := rk_lt _ _
  pre_past x a _ _ c h :=
    W.preK_congr x a c.1.1 _ (fun hp => rk_pos _ _ fun e => hp (c.2.2.2 e)) h
  sep := W.sep
  count := W.count

/-- A layout with a larger count. -/
def Enc.mono {N N' : ℕ} (E : Enc N) (h : N ≤ N') : Enc N' :=
  { E with count := fun x a v => (E.count x a v).trans h }

/-- The layout of the protocol with the count of Lemma 1.2(a). -/
def E_C1_a (W : Wire) : Enc 50721536 := (E_C1 W).mono (by norm_num)

/-- The layout of the protocol with the count of Lemma 1.2(c), which Theorem 8.1 uses. -/
def E_C1_c (W : Wire) : Enc 4465382391808 := (E_C1 W).mono (by norm_num)

/-- The tag and chunk index of the `H_off` input of an offset: its level, its object, group 0,
and `⌊coordinate / 4096⌋`; the element is `coordinate mod 4096`. -/
theorem E_C1_lab (W : Wire) (i : OffIx) :
    ((E_C1 W).lab ((E_C1 W).ch i)).1.val = (adr i).2.1.val
      ∧ ((E_C1 W).lab ((E_C1 W).ch i)).2.1.val = (adr i).2.2.1.val
      ∧ ((E_C1 W).lab ((E_C1 W).ch i)).2.2.1.val = 0
      ∧ ((E_C1 W).lab ((E_C1 W).ch i)).2.2.2.val = W.crd i / 4096
      ∧ ((E_C1 W).pos i).val = W.crd i % 4096 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The absorbed prefix at the key of an offset. -/
theorem E_C1_pre (W : Wire) (x : Request) (a : NonOff) (v : OffIx → Zq) (i : OffIx) :
    (E_C1 W).pre x a v ((E_C1 W).ch i) = W.preK x a v (adr i).1 (rkI i) := rfl

/-- The prefix at a key of root phase `n` is `Y_0`, the fold-0 nonce `n`, and the absorbs of
the phase. -/
theorem preK_phase (W : Wire) (x : Request) (a : NonOff) (v : OffIx → Zq) (n : Fin 256)
    (r : ℕ) :
    W.preK x a v (some n) r
      = W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r) := rfl

/-- The canonical LEB128 form of a 12-bit nonce, zero-padded to one 8-byte word. -/
def lebN (n t : ℕ) : ℕ :=
  if t = 0 then (if n < 128 then n else 128 + n % 128)
  else if t = 1 then (if n < 128 then 0 else n / 128)
  else 0

theorem lebN_lt (n t : ℕ) (hn : n < 4096) : lebN n t < 256 := by
  unfold lebN
  split_ifs <;> omega

def lebWord (n : Fin 4096) : Fin 8 → Fin 256 := fun t => ⟨lebN n.val t.val, lebN_lt _ _ n.isLt⟩

theorem lebWord_inj : Function.Injective lebWord := by
  intro n n' h
  have h0 : lebN n.val 0 = lebN n'.val 0 := congrArg Fin.val (congrFun h 0)
  have h1 : lebN n.val 1 = lebN n'.val 1 := congrArg Fin.val (congrFun h 1)
  have := n.isLt
  have := n'.isLt
  unfold lebN at h0 h1
  simp only [↓reduceIte, one_ne_zero] at h0 h1
  apply Fin.ext
  split_ifs at h0 h1 <;> omega

/-- **The layout data are not vacuous.** A `Wire` exists, with the nonce in its wire form. -/
theorem Wire.nonempty : Nonempty Wire :=
  ⟨{ Msg := Fin 8 → Fin 256
     nonce := lebWord
     nonce_inj := lebWord_inj
     perm := fun _ _ => Equiv.refl _
     head := fun _ _ => []
     y0 := fun _ _ _ => []
     body := fun _ _ _ _ _ => []
     len_le := fun n x a v => by
       simp [Wire0.full, Wire0.preK, Wire0.tail] }⟩

/-- **The transfer hypothesis for the layout of the protocol.** -/
theorem hT_C1 (W : Wire) (x : (C1Derived (E_C1 W)).Request) :
    uPr ((C1Derived (E_C1 W)).Pre × (C1Derived (E_C1 W)).Derive
          × (Fin 256 → (C1Derived (E_C1 W)).Phase))
        (fun ω => (C1Derived (E_C1 W)).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1Derived (E_C1 W)).Pre × (Fin 256 → (C1Derived (E_C1 W)).Phase))
          (fun ω => (C1Derived (E_C1 W)).run x ω.1 ω.2 = none)
        + epsSamp + epsColl :=
  hT (E_C1 W) (by norm_num) x

/-- **Theorem 8.1 for model M on the layout of the protocol, from the ideal bound.** -/
theorem abortBound_C1 (W : Wire) (hI : AbortBoundIdeal C1Ideal) :
    AbortBound (C1Derived (E_C1 W)) :=
  abortBound_derived (E_C1 W) (by norm_num) hI

end C1

end AkitaOffset

end

#print axioms AkitaOffset.C1.slen_total
#print axioms AkitaOffset.C1.chunks_total
#print axioms AkitaOffset.C1.adr_inj
#print axioms AkitaOffset.C1.adr_good
#print axioms AkitaOffset.C1.adr_surj
#print axioms AkitaOffset.C1.Wire0.ch_surj
#print axioms AkitaOffset.C1.Wire0.addr_inj
#print axioms AkitaOffset.C1.Wire0.preK_congr
#print axioms AkitaOffset.C1.Wire0.sep
#print axioms AkitaOffset.C1.Wire.count
#print axioms AkitaOffset.C1.E_C1
#print axioms AkitaOffset.C1.E_C1_a
#print axioms AkitaOffset.C1.E_C1_c
#print axioms AkitaOffset.C1.E_C1_lab
#print axioms AkitaOffset.C1.E_C1_pre
#print axioms AkitaOffset.C1.lebWord_inj
#print axioms AkitaOffset.C1.Wire.nonempty
#print axioms AkitaOffset.C1.hT_C1
#print axioms AkitaOffset.C1.abortBound_C1
