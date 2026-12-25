/-! ## Terminal acceptance (completeness.md Lemma 7.8) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-! ### Masks have 31 entries `±1` -/

theorem signedMask_abs_sum {n : ℕ} (S : Finset (Fin n)) (σ : ℕ) :
    ∑ i, |signedMask S σ i| = (#S : ℤ) := by
  have h : ∀ i, |signedMask S σ i| = if i ∈ S then 1 else 0 := by
    intro i
    unfold signedMask
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_boole]
  simp

theorem card_colexSet_le (n m r : ℕ) : #(colexSet n m r) ≤ m := by
  unfold colexSet
  split_ifs with h
  · have hmem : (colexSets n m).orderEmbOfFin rfl ⟨r, h⟩
        ∈ (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding :=
      Finset.orderEmbOfFin_mem (colexSets n m) rfl ⟨r, h⟩
    obtain ⟨S, hS, hSe⟩ := mem_map.1 hmem
    rw [← hSe]
    exact (mem_powersetCard.1 hS).2.le
  · simp

theorem mask31_abs_sum (cand : ℕ) : ∑ i, |mask31 cand i| ≤ 31 := by
  unfold mask31
  rw [signedMask_abs_sum]
  exact_mod_cast card_colexSet_le 128 31 _

theorem poolMasks_mask {F : Filter} {n W : ℕ} {pool : Fin n → Fin (2 ^ 130)}
    {m : Fin W → Fin 128 → ℤ} (h : poolMasks F W pool = some m) (r : Fin W) :
    ∃ cand, m r = mask31 cand := by
  unfold poolMasks at h
  split_ifs at h with hW
  obtain rfl := Option.some.inj h
  exact ⟨_, rfl⟩

/-! ### The response is small -/

theorem negMul_abs_le {d : ℕ} (c s : Fin d → ℤ) {B : ℤ} (hs : ∀ j, |s j| ≤ B) (k : Fin d) :
    |negMul c s k| ≤ (∑ i, |c i|) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hs k)
  unfold negMul
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin d,
      |if (i.val + j.val) % d = k.val then
          (if i.val + j.val < d then c i * s j else -(c i * s j)) else 0|
        ≤ if (i.val + j.val) % d = k.val then |c i| * B else 0 := by
    intro j
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    · rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    · simp
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hcard : #(univ.filter fun j : Fin d => (i.val + j.val) % d = k.val) ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have h : (i.val + a.val) % d = (i.val + b.val) % d := ha.trans hb.symm
    have h' : a.val % d = b.val % d := Nat.ModEq.add_left_cancel' i.val h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
    exact Fin.ext h'
  have hc : (#(univ.filter fun j : Fin d => (i.val + j.val) % d = k.val) : ℤ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith [mul_nonneg (abs_nonneg (c i)) hB]

theorem foldZ_abs_le {R P : ℕ} (masks : Fin R → Fin 128 → ℤ)
    (hm : ∀ r, ∃ cand, masks r = mask31 cand) (c : ℕ → Fin 128 → ℤ) (hc : ∀ n j, |c n j| ≤ 32)
    (p : Fin P) (k : Fin 128) : |foldZ masks c p k| ≤ R * 1984 := by
  unfold foldZ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ r : Fin R, |negMul (masks r) (pack (c (r.val * P + p.val))) k| ≤ 1984 := by
    intro r
    obtain ⟨cand, hr⟩ := hm r
    rw [hr]
    refine (negMul_abs_le _ _ (B := 64) (fun j => ?_) k).trans ?_
    · have := pack_abs_le (hc (r.val * P + p.val)) j
      linarith
    · have := mask31_abs_sum cand
      linarith
  refine (sum_le_sum fun r _ => h r).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Legal stage inputs have digits in `[-32, 32]` -/

theorem lowDigit_abs (x : ℤ) : |lowDigit 64 x| ≤ 32 := by
  have h := lowDigit_mem even_64 (by norm_num) x
  rw [offsets, half_64, mem_Ico] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem top_bound {x B B' : ℤ} (h : -B ≤ x ∧ x ≤ B) (hB : B + 32 ≤ 64 * B') :
    -B' ≤ top 64 x ∧ top 64 x ≤ B' := by
  rw [top_eq (by norm_num), half_64]
  push_cast
  constructor <;> omega

theorem fieldRep_bound (b δ : ℕ) (v : Zq) :
    -4294967296 ≤ fieldRep b δ v ∧ fieldRep b δ v ≤ 4294967296 := by
  have h : v.val < 4294967197 := ZMod.val_lt v
  have hq : ((q : ℕ) : ℤ) = 4294967197 := by norm_num [q]
  unfold fieldRep
  rw [hq]
  split_ifs <;> constructor <;> omega

theorem top5_abs {x : ℤ} (h : -4294967296 ≤ x ∧ x ≤ 4294967296) : |(top 64)^[5] x| ≤ 32 := by
  have h1 := top_bound h (B' := 67108865) (by norm_num)
  have h2 := top_bound h1 (B' := 1048577) (by norm_num)
  have h3 := top_bound h2 (B' := 16385) (by norm_num)
  have h4 := top_bound h3 (B' := 257) (by norm_num)
  have h5 := top_bound h4 (B' := 5) (by norm_num)
  show |top 64 (top 64 (top 64 (top 64 (top 64 x))))| ≤ 32
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]

theorem digit6_abs (v : Zq) (d : ℕ) : |digit 64 6 (fieldRep 64 6 v) d| ≤ 32 := by
  unfold digit
  split_ifs
  · exact lowDigit_abs _
  · exact top5_abs (fieldRep_bound 64 6 v)

theorem cells_abs_le {nR nF : ℕ} (S : Wit nR nF (0 + 0)) (hy : InRange (-2080) 2015 S.y)
    (n : ℕ) (j : Fin 128) : |cells lay5 noBin S n j| ≤ 32 := by
  by_cases h1 : n < nR * 2
  · obtain ⟨m, hm, e, he, rfl⟩ : ∃ m < nR, ∃ e < 2, n = e + 2 * m :=
      ⟨n / 2, by omega, n % 2, by omega, by omega⟩
    rw [show cells lay5 noBin S (e + 2 * m) j = digit 64 2 (S.y ⟨m, hm⟩ j) e from
      cells_resp S ⟨m, hm⟩ ⟨e, he⟩ j]
    interval_cases e
    · rw [digit2_zero]
      exact lowDigit_abs _
    · rw [digit2_one, top_eq (by norm_num), half_64]
      have h := hy ⟨m, hm⟩ j
      push_cast
      rw [abs_le]
      constructor <;> omega
  · by_cases h2 : n < nR * 2 + nF * 6
    · obtain ⟨f, hf, d, hd, rfl⟩ : ∃ f < nF, ∃ d < 6, n = nR * 2 + (d + 6 * f) :=
        ⟨(n - nR * 2) / 6, by omega, (n - nR * 2) % 6, by omega, by omega⟩
      rw [show cells lay5 noBin S (nR * 2 + (d + 6 * f)) j
        = digit 64 6 (fieldRep 64 6 (S.fld ⟨f, hf⟩ j)) d from cells_fld S ⟨f, hf⟩ ⟨d, hd⟩ j]
      exact digit6_abs _ _
    · rw [cells_zero S n (by omega)]
      norm_num

/-! ### The payload fits -/

theorem riceBits_le (z : Fin 128 → Fin 128 → ℤ) (hn : normSq z ≤ 1135350370) :
    riceBits z ≤ 8 * 24576 := by
  have key : ∀ p k, (67328 : ℤ) * (((if 0 ≤ z p k then (2 * z p k).toNat
      else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ) ≤ 69169 + z p k ^ 2 := by
    intro p k
    split_ifs with h0
    · have h1 : (((2 * z p k).toNat / 256 : ℕ) : ℤ) * 256 ≤ 2 * z p k := by
        have := Nat.div_mul_le_self (2 * z p k).toNat 256
        have e : (((2 * z p k).toNat : ℕ) : ℤ) = 2 * z p k := Int.toNat_of_nonneg (by linarith)
        rw [← e]
        exact_mod_cast this
      nlinarith [sq_nonneg (z p k - 263)]
    · have h1 : (((-2 * z p k - 1).toNat / 256 : ℕ) : ℤ) * 256 ≤ -2 * z p k - 1 := by
        have := Nat.div_mul_le_self (-2 * z p k - 1).toNat 256
        have e : (((-2 * z p k - 1).toNat : ℕ) : ℤ) = -2 * z p k - 1 :=
          Int.toNat_of_nonneg (by omega)
        rw [← e]
        exact_mod_cast this
      nlinarith [sq_nonneg (z p k + 263)]
  have h2 : (67328 : ℤ) * ((∑ p : Fin 128, ∑ k : Fin 128,
      (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ)
      ≤ 16384 * 69169 + normSq z := by
    calc (67328 : ℤ) * ((∑ p : Fin 128, ∑ k : Fin 128,
          (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ)
        = ∑ p : Fin 128, ∑ k : Fin 128, (67328 : ℤ) * (((if 0 ≤ z p k then (2 * z p k).toNat
            else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ) := by
          push_cast
          simp only [mul_sum]
      _ ≤ ∑ p : Fin 128, ∑ k : Fin 128, (69169 + z p k ^ 2) :=
          sum_le_sum fun p _ => sum_le_sum fun k _ => key p k
      _ = 16384 * 69169 + normSq z := by
          unfold normSq
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have h3 : riceBits z = 147456 + ∑ p : Fin 128, ∑ k : Fin 128,
      (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 := by
    unfold riceBits
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h3]
  omega

/-- **completeness.md Lemma 7.8.** For a legal `S_T`, a terminal attempt whose pool gives five
masks and whose response passes the cap `‖z_T‖² ≤ 1,135,350,370` is admitted: every coordinate
has magnitude at most `5·31·64 = 9,920 < 2^15`, and the Rice payload is at most
`147,456 + 33,694` bits. -/
theorem admT_of_cap (F : Filter) (s : St 6) (hs : Legal6 s) (a : At 6)
    (m : Fin 5 → Fin 128 → ℤ) (hm : poolMasks F 5 a = some m)
    (hcap : normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : admT F s a := by
  refine ⟨m, hm, fun p k => ?_, riceBits_le _ hcap, hcap⟩
  have h := foldZ_abs_le m (poolMasks_mask hm) (cells lay5 noBin s) (cells_abs_le s hs) p k
  rw [abs_le] at h
  push_cast at h
  constructor <;> linarith [h.1, h.2]

/-! ### The Markov identity on the inner set (completeness.md Section 2.3) -/

/-- The masks of weight 31: entries in `{0, ±1}`, exactly 31 of them nonzero. -/
def Shell31 (c : Fin 128 → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #(univ.filter fun i => c i ≠ 0) = 31

/-- A family of masks with mean zero and second-moment matrix `(31/128)·Id`
(`admissionlaw/orbit.md` line 16; archive `proof.md`, "Why the outer family is exactly
isotropic", applied to the inner level set). -/
structure Isotropic (I : Finset (Fin 128 → ℤ)) : Prop where
  mean : ∀ i, ∑ c ∈ I, c i = 0
  cross : ∀ i j, i ≠ j → ∑ c ∈ I, c i * c j = 0
  diag : ∀ i, 128 * ∑ c ∈ I, c i ^ 2 = #I * 31

/-- The sampling law of one attempt with a pool of `n` candidates and `W` masks, relative to a
set `I` of masks (archive `proof.md`, "Why the paper's inputs satisfy the assumptions", last
paragraph; `orbit.md` lines 12 to 16): the event `G` that the pool gives `W` masks, all in `I`,
has probability at least `g`, and on `G` the masks are independent and uniform on `I`. Stated as
one inequality: `Pr[G and A(masks)] ≥ g · Pr_{I^W}[A]` for every event `A`. -/
def PoolLaw (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) (g : ℝ) : Prop :=
  ∀ A : (Fin W → Fin 128 → ℤ) → Prop,
    g * (#((Fintype.piFinset fun _ : Fin W => I).filter A) : ℝ)
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)

/-- **Hypothesis (slice 3, challenge filter).** The inner set `I = {ρ < 13 − 351·2^-48}` of the
shell is nonempty and isotropic, and for every filter between the two level sets one attempt
with a pool of `n` candidates has the sampling law above with constant `g`. -/
def MaskLaw (W n : ℕ) (g : ℝ) : Prop :=
  ∃ I : Finset (Fin 128 → ℤ), (∀ c, c ∈ I ↔ Shell31 c ∧ Inner c) ∧ I.Nonempty ∧ Isotropic I ∧
    ∀ F : Filter, PoolLaw F I W n g

/-- The signed shift of `s` by `i` positions in `ℤ[X]/(X^128 + 1)`. -/
def shiftT (s : Fin 128 → ℤ) (i k : Fin 128) : ℤ :=
  ∑ j : Fin 128, if (i.val + j.val) % 128 = k.val then
    (if i.val + j.val < 128 then s j else -s j) else 0

theorem negMul_eq (c s : Fin 128 → ℤ) (k : Fin 128) :
    negMul c s k = ∑ i, c i * shiftT s i k := by
  unfold negMul shiftT
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem sum_sq_of_injective {f : Fin 128 → Fin 128} (hf : Function.Injective f)
    (a : Fin 128 → ℤ) :
    ∑ k, (∑ j, if f j = k then a j else 0) * (∑ j, if f j = k then a j else 0)
      = ∑ j, a j * a j := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ k, ∑ j', (if f j = k then a j else 0) * (if f j' = k then a j' else 0)
      = if f j = k then a j * ∑ j', (if f j' = k then a j' else 0) else 0 := by
    intro k
    split_ifs
    · rw [mul_sum]
    · simp
  simp only [h, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_eq_single j (fun b _ hb => by
    have : f b ≠ f j := fun h => hb (hf h)
    simp [this]) (by simp)]
  simp

theorem shiftT_sq_sum (s : Fin 128 → ℤ) (i : Fin 128) :
    ∑ k, shiftT s i k * shiftT s i k = ∑ j, s j * s j := by
  have hf : Function.Injective fun j : Fin 128 =>
      (⟨(i.val + j.val) % 128, Nat.mod_lt _ (by norm_num)⟩ : Fin 128) := by
    intro a b hab
    have h : (i.val + a.val) % 128 = (i.val + b.val) % 128 := Fin.mk.inj hab
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  have h := sum_sq_of_injective hf fun j => if i.val + j.val < 128 then s j else -s j
  have e1 : ∀ k : Fin 128, shiftT s i k
      = ∑ j : Fin 128, if (⟨(i.val + j.val) % 128, Nat.mod_lt _ (by norm_num)⟩ : Fin 128) = k
          then (if i.val + j.val < 128 then s j else -s j) else 0 := by
    intro k
    unfold shiftT
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.ext_iff]
  simp only [e1]
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem iso_mean_row {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (s : Fin 128 → ℤ)
    (k : Fin 128) : ∑ c ∈ I, negMul c s k = 0 := by
  simp only [negMul_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hI.mean, zero_mul, sum_const_zero]

/-- One row: `Σ_{c ∈ I} ‖c·s‖² = 31·|I|·‖s‖²`. -/
theorem iso_row {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (s : Fin 128 → ℤ) :
    ∑ c ∈ I, ∑ k, negMul c s k * negMul c s k = #I * 31 * ∑ j, s j * s j := by
  have h1 : ∀ c : Fin 128 → ℤ, ∑ k, negMul c s k * negMul c s k
      = ∑ i, ∑ i', c i * c i' * ∑ k, shiftT s i k * shiftT s i' k := by
    intro c
    simp only [negMul_eq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [h1]
  have h2 : ∑ c ∈ I, ∑ i, ∑ i', c i * c i' * ∑ k, shiftT s i k * shiftT s i' k
      = ∑ i, ∑ i', (∑ c ∈ I, c i * c i') * ∑ k, shiftT s i k * shiftT s i' k := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
  rw [h2]
  have h3 : ∀ i : Fin 128, ∑ i', (∑ c ∈ I, c i * c i') * ∑ k, shiftT s i k * shiftT s i' k
      = (∑ c ∈ I, c i ^ 2) * ∑ j, s j * s j := by
    intro i
    rw [Finset.sum_eq_single i (fun i' _ h => by rw [hI.cross i i' (Ne.symm h), zero_mul])
      (by simp), shiftT_sq_sum]
    simp only [sq]
  simp only [h3]
  rw [← Finset.sum_mul]
  have h4 : (128 : ℤ) * ∑ i : Fin 128, ∑ c ∈ I, c i ^ 2 = 128 * (#I * 31) := by
    rw [mul_sum]
    simp only [hI.diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h5 : ∑ i : Fin 128, ∑ c ∈ I, c i ^ 2 = #I * 31 := by linarith
  rw [h5]

theorem pi_sum_single {W : ℕ} (I : Finset (Fin 128 → ℤ)) (g : (Fin 128 → ℤ) → ℤ) (r : Fin W) :
    (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), g (m r)
      = (#I : ℤ) ^ W * ∑ c ∈ I, g c := by
  cases W with
  | zero => exact r.elim0
  | succ W' =>
    have h := Finset.prod_univ_sum (fun _ : Fin (W' + 1) => I)
      (fun i c => if i = r then g c else 1)
    have h1 : ∀ m : Fin (W' + 1) → Fin 128 → ℤ,
        ∏ i, (if i = r then g (m i) else 1) = g (m r) := fun m => by
      rw [Finset.prod_ite_eq' univ r fun i => g (m i)]
      simp
    simp only [h1] at h
    rw [← h]
    have h2 : ∀ i : Fin (W' + 1), ∑ c ∈ I, (if i = r then g c else (1 : ℤ))
        = Function.update (fun _ => (#I : ℤ)) r (∑ c ∈ I, g c) i := by
      intro i
      by_cases hi : i = r
      · subst hi
        simp
      · simp [hi]
    simp only [h2]
    rw [Finset.prod_update_of_mem (mem_univ r), prod_const, Finset.card_univ_sdiff,
      Fintype.card_fin, card_singleton, Nat.add_sub_cancel]
    ring

theorem pi_sum_pair_zero {W : ℕ} (I : Finset (Fin 128 → ℤ)) (g h : (Fin 128 → ℤ) → ℤ)
    {r r' : Fin W} (hr : r ≠ r') (hg : ∑ c ∈ I, g c = 0) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), g (m r) * h (m r') = 0 := by
  have hp := Finset.prod_univ_sum (fun _ : Fin W => I)
    (fun i c => (if i = r then g c else 1) * (if i = r' then h c else 1))
  have h1 : ∀ m : Fin W → Fin 128 → ℤ,
      ∏ i, ((if i = r then g (m i) else 1) * (if i = r' then h (m i) else 1))
        = g (m r) * h (m r') := fun m => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ r fun i => g (m i),
      Finset.prod_ite_eq' univ r' fun i => h (m i)]
    simp
  simp only [h1] at hp
  rw [← hp]
  refine Finset.prod_eq_zero (mem_univ r) ?_
  simp [hr, hg]

/-- **The Markov identity** of completeness.md Section 2.3 for masks independent and uniform
on an isotropic set: `Σ_{m ∈ I^W} ‖z‖² = |I|^W · 31 · E(S)`, with `z = foldZ m c` over `P`
positions and `E(S)` the physical energy of the `W·P` cells. -/
theorem iso_normSq {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (hne : I.Nonempty) (W P : ℕ)
    (c : ℕ → Fin 128 → ℤ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), normSq (foldZ (P := P) m c)
      = (#I : ℤ) ^ W * (31 * ∑ p : Fin P, ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j) := by
  have hI0 : (0 : ℤ) < #I := by exact_mod_cast card_pos.2 hne
  have hp : ∀ p : Fin P, (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I),
      ∑ k, foldZ m c p k ^ 2
      = (#I : ℤ) * ((#I : ℤ) ^ W * (31 * ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j)) := by
    intro p
    have h1 : ∀ m : Fin W → Fin 128 → ℤ, ∑ k, foldZ m c p k ^ 2
        = ∑ k, ∑ r : Fin W, ∑ r' : Fin W, negMul (m r) (pack (c (r.val * P + p.val))) k
            * negMul (m r') (pack (c (r'.val * P + p.val))) k := by
      intro m
      unfold foldZ
      simp only [sq, Finset.sum_mul_sum]
    simp only [h1]
    rw [Finset.sum_comm, mul_sum]
    have h2 : ∀ k : Fin 128, (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I),
        ∑ r : Fin W, ∑ r' : Fin W, negMul (m r) (pack (c (r.val * P + p.val))) k
          * negMul (m r') (pack (c (r'.val * P + p.val))) k
        = ∑ r : Fin W, (#I : ℤ) ^ W * ∑ x ∈ I,
            negMul x (pack (c (r.val * P + p.val))) k
              * negMul x (pack (c (r.val * P + p.val))) k := by
      intro k
      rw [Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single r (fun r' _ hr' =>
        pi_sum_pair_zero I (fun x => negMul x (pack (c (r.val * P + p.val))) k)
          (fun x => negMul x (pack (c (r'.val * P + p.val))) k) (Ne.symm hr')
          (iso_mean_row hI _ k)) (by simp)]
      exact pi_sum_single I
        (fun x => negMul x (pack (c (r.val * P + p.val))) k
          * negMul x (pack (c (r.val * P + p.val))) k) r
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [← mul_sum]
    have h3 : ∀ r : Fin W, ∑ k, ∑ x ∈ I, negMul x (pack (c (r.val * P + p.val))) k
        * negMul x (pack (c (r.val * P + p.val))) k
        = #I * 31 * ∑ j, pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j :=
      fun r => by rw [Finset.sum_comm, iso_row hI]
    simp only [h3, ← mul_sum]
    ring
  have hp' : ∀ p : Fin P, ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), ∑ k, foldZ m c p k ^ 2
      = (#I : ℤ) ^ W * (31 * ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j) :=
    fun p => mul_left_cancel₀ hI0.ne' (hp p)
  unfold normSq
  rw [Finset.sum_comm]
  simp only [hp', ← mul_sum]

/-- The physical energy of `W·P` cells, by position and row. -/
theorem energy_rows (W P : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy (W * P) c = ((∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j : ℤ) : ℝ) := by
  unfold energy
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun n => ∑ j : Fin 128, pack (c n) j ^ 2) (W * P),
    ← (finProdFinEquiv (m := W) (n := P)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  have e : ((finProdFinEquiv (r, p) : Fin (W * P)) : ℕ) = r.val * P + p.val := by
    show p.val + P * r.val = r.val * P + p.val
    ring
  rw [e]
  exact sum_congr rfl fun j _ => sq _

/-! ### One terminal attempt and the 4,096 retries (completeness.md Lemma 7.10) -/

/-- One terminal attempt on a legal `S_T` with `E(S_T) ≤ x` is admitted with probability at
least `g (1 − 31 x / cap_T)`: Lemma 7.8 and Markov with the identity on `I`. -/
theorem admT_prob {g : ℝ} (hL : MaskLaw 5 151 g) (hg : 0 ≤ g) (F : Filter) (s : St 6)
    (hs : Legal6 s) {x : ℝ} (hE : ET s ≤ x) :
    g * (1 - 31 * x / 1135350370) ≤ uPr (At 6) (admT F s) := by
  obtain ⟨I, -, hne, hI, hlaw⟩ := hL
  have hlaw' := hlaw F (fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ 5 := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hmono : uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 5 => I) ∧
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ uPr (At 6) (admT F s) :=
    uPr_mono fun a ⟨m, hm, _, hcap⟩ => admT_of_cap F s hs a m hm hcap
  have hsum := iso_normSq hI hne 5 128 (cells lay5 noBin s)
  have hEn : ET s = ((∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j : ℤ) : ℝ) :=
    energy_rows 5 128 (cells lay5 noBin s)
  set En : ℤ := ∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j with hEnd
  set Pi5 := Fintype.piFinset fun _ : Fin 5 => I with hPi5
  have hcardPi5 : (#Pi5 : ℝ) = (#I : ℝ) ^ 5 := by
    rw [hPi5, Fintype.card_piFinset]
    simp
  have hbad : (1135350370 : ℤ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℤ) ^ 5 * (31 * En) := by
    rw [← hsum]
    calc (1135350370 : ℤ) * #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
        = ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370), 1135350370 := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370),
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi5, normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi5.filter fun m =>
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
      + #(Pi5.filter fun m => ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      = (#I : ℝ) ^ 5 := by
    rw [← hcardPi5]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (1135350370 : ℝ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℝ) ^ 5 * (31 * x) := by
    have h1 : ((1135350370 : ℤ) * #(Pi5.filter fun m =>
        ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
        ≤ (((#I : ℤ) ^ 5 * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ 5 * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ 5 * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
      ≤ #(Pi5.filter fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
    have e : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
        = (#I : ℝ) ^ 5 - (#I : ℝ) ^ 5 * (31 * x) / 1135350370 := by ring
    rw [e]
    have h3 : (#I : ℝ) ^ 5 * (31 * x) / 1135350370
        ≥ #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
      ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := by
    calc (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
        = g * ((#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)) := by ring
      _ ≤ g * #(Pi5.filter fun m =>
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ (#I : ℝ) ^ 5 * uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
            m ∈ Pi5 ∧
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
          convert hlaw'
      _ ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := mul_le_mul_of_nonneg_left hmono hI0.le
  exact le_of_mul_le_mul_left h4 hI0

/-- `K` independent uniform attempts are all rejected with probability `(1 − p)^K`. -/
theorem uPr_exhaust {α : Type} [Fintype α] [Nonempty α] (adm : α → Prop) (K : ℕ) :
    uPr (Fin K → α) (fun x => ∀ k, ¬ adm (x k)) = (1 - uPr α adm) ^ K := by
  rw [← unif_Pr adm, ← Chain.Pr_exhaust (unif α) adm K]
  symm
  refine Pr_eq_uPr_of_const _ (fun x => ?_) _
  simp only [Chain.attempts, Chain.FinProb.pi, unif, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow]
  rw [one_div_pow]

theorem uPr_le_one {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [← unif_Pr]
  exact (unif α).Pr_le_one A

/-- The constant `g_5 = (1 − 2^-79)(1 − 0.00091)^5` of completeness.md Section 2.3. -/
def g5 : ℝ := (1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ 5

/-- **Row `T_Tex`** (completeness-v2.md Section 7.7, completeness.md Lemmas 7.8 and 7.10): for
every legal `S_T` with `E(S_T) ≤ x_T ≤ 36,098,785`, all 4,096 terminal attempts are rejected
with probability at most `(1 − g_5 (1 − 31 x_T/cap_T))^4096 ≤ 3.9·10⁻²⁶`. -/
theorem rowTex (hL : MaskLaw 5 151 g5) {xT : ℝ} (hx : xT ≤ 36098785) :
    RowTex xT (3.9 / 10 ^ 26) := by
  intro F s hs hE
  have hg : (0.9954 : ℝ) ≤ g5 := by
    unfold g5
    norm_num
  have hp := admT_prob hL (le_trans (by norm_num) hg) F s hs (hE.trans hx)
  have hp1 := uPr_le_one (admT F s)
  have hlow : (0.01428 : ℝ) ≤ uPr (At 6) (admT F s) := by
    refine le_trans ?_ hp
    have h1 : (0.9954 : ℝ) * (1 - 31 * 36098785 / 1135350370)
        ≤ g5 * (1 - 31 * 36098785 / 1135350370) :=
      mul_le_mul_of_nonneg_right hg (by norm_num)
    refine le_trans ?_ h1
    norm_num
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 - uPr (At 6) (admT F s) ≤ 1 - 0.01428)
    4096).trans ?_
  have h1 : ((1 : ℝ) - 0.01428) ^ 16 ≤ 0.7945 := by norm_num
  have h2 : (0.7945 : ℝ) ^ 16 ≤ 0.02521 := by norm_num
  have h3 : (0.02521 : ℝ) ^ 16 ≤ 3.9 / 10 ^ 26 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.01428) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.01428) ^ 4096 = ((((1 : ℝ) - 0.01428) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.7945 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.02521 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 3.9 / 10 ^ 26 := h3

end C1

end AkitaOffset
