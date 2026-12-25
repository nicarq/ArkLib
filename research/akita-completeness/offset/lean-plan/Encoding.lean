import Mathlib

/-! The encoding charge of the L4 fold: `admissionlaw/orbit.md` ("Encoding charge") with the
offset port of `offset/budget/budget.py` (`encoding_bound(True)`), which `offset/completeness.md`
Lemma 7.6 uses as `ε(E*_4) ≤ 0.000157056`.

Main statements, on the definitions of `Model.lean`:
* `C1.encoding_charge`: for every filter, binary layout and legal `S_4`, one L4 attempt has the
  pool give eight masks, all in the inner level set, and the tested value `z_4 + o` outside
  `[-2080, 2015]` with probability at most `Enc.eps (E4 bl s)`.
* `Enc.eps_mono` and `Enc.eps_star`: `eps` is nondecreasing and
  `eps 24558997.5 ≤ 0.000157056`.
* `C1.not_adm4_le`: the split of a rejected attempt that the exhaustion row `Row4ex` needs.

Hypotheses, proved in other slices: `Enc.Facts I` (the inner set lies in the shell, is
symmetric, has mass at least `12/25` of the shell and second moment `(31/128)·Id`;
`Filter.lean`) and `C1.PoolUpper F I 8 172` (the product law of the filtered pool;
`Annulus.lean`).

`lean-check.sh` checks single files, so these blocks are restated with identical text:
`PackedConv.lean` lines 18 to 155, `TopRows.lean` lines 27 to 222 (Maclaurin's inequality), the
definitions of `Model.lean` that the statements read, and lemmas on `pack`, `negMul` and the
cells of `S_4` from `Terminal.lean` and `L4Entry.lean`. `encoding/build.sh` copies them. -/

open Finset

namespace PackedConv

section Pack

variable {α α' : Type*}

/-- The packed number of the weighted family `(s, w, g)` in base `β`. -/
def pack (β : ℕ) (s : Finset α) (w g : α → ℕ) : ℕ := ∑ a ∈ s, w a * β ^ g a

theorem pack_congr {β : ℕ} {s s' : Finset α} {w g g' : α → ℕ} (hs : s = s')
    (hg : ∀ a ∈ s', g a = g' a) : pack β s w g = pack β s' w g' := by
  subst hs
  exact sum_congr rfl fun a ha => by rw [hg a ha]

theorem pack_split (β : ℕ) (s : Finset α) (w g : α → ℕ)
    (t : ℕ) [DecidablePred fun a => g a < t] [DecidablePred fun a => t ≤ g a] :
    pack β s w g = pack β (s.filter fun a => g a < t) w g +
      β ^ t * pack β (s.filter fun a => t ≤ g a) w (fun a => g a - t) := by
  unfold pack
  rw [← sum_filter_add_sum_filter_not s (fun a => g a < t)]
  congr 1
  rw [mul_sum]
  have hf : (s.filter fun a => ¬ g a < t) = s.filter fun a => t ≤ g a :=
    filter_congr fun a _ => not_lt
  rw [hf]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_filter.mp ha).2
  rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' h]

theorem pack_lt_pow {β : ℕ} (s : Finset α) (w g : α → ℕ) (n : ℕ) (hg : ∀ a ∈ s, g a < n)
    (hw : ∑ a ∈ s, w a < β) : pack β s w g < β ^ n := by
  classical
  induction n generalizing s with
  | zero =>
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [pack]
  | succ n ih =>
    have hlow : pack β (s.filter fun a => g a < n) w g < β ^ n :=
      ih _ (fun a ha => (mem_filter.mp ha).2)
        ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    have hhigh : pack β (s.filter fun a => n ≤ g a) w (fun a => g a - n) ≤ β - 1 := by
      have h1 : pack β (s.filter fun a => n ≤ g a) w (fun a => g a - n) =
          ∑ a ∈ s.filter fun a => n ≤ g a, w a := by
        refine sum_congr rfl fun a ha => ?_
        have h := mem_filter.mp ha
        have : g a - n = 0 := by have := hg a h.1; omega
        show w a * β ^ (g a - n) = w a
        rw [this, pow_zero, mul_one]
      have h2 : ∑ a ∈ s.filter (fun a => n ≤ g a), w a ≤ ∑ a ∈ s, w a :=
        sum_le_sum_of_subset (filter_subset _ _)
      omega
    rw [pack_split β s w g n]
    obtain ⟨c, rfl⟩ : ∃ c, β = c + 1 := ⟨β - 1, by omega⟩
    calc _ < (c + 1) ^ n + (c + 1) ^ n * c :=
          add_lt_add_of_lt_of_le hlow (Nat.mul_le_mul_left _ hhigh)
      _ = (c + 1) ^ (n + 1) := by ring

theorem pack_div [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (t : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g / β ^ t = pack β (s.filter fun a => t ≤ g a) w (fun a => g a - t) := by
  have hlow : pack β (s.filter fun a => g a < t) w g < β ^ t :=
    pack_lt_pow _ w g t (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pack_split β s w g t, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < β) t),
    Nat.div_eq_of_lt hlow, zero_add]

theorem pack_mod [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (n : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g % β ^ n = pack β (s.filter fun a => g a < n) w g := by
  have hlow : pack β (s.filter fun a => g a < n) w g < β ^ n :=
    pack_lt_pow _ w g n (fun a ha => (mem_filter.mp ha).2)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pack_split β s w g n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

theorem pack_mod_pred {β : ℕ} (hβ : 1 ≤ β) (s : Finset α) (w g : α → ℕ) :
    pack β s w g % (β - 1) = (∑ a ∈ s, w a) % (β - 1) := by
  have h1 : ((β : ℕ) : ZMod (β - 1)) = 1 := by
    have h : (1 : ℕ) ≡ β [MOD β - 1] := (Nat.modEq_iff_dvd' hβ).2 dvd_rfl
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).symm
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  simp [pack, h1]

/-- A tail weight of a packed family is one division and one remainder. -/
theorem tail_weight [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (t : ℕ)
    (hw : ∑ a ∈ s, w a + 1 < β) :
    pack β s w g / β ^ t % (β - 1) = ∑ a ∈ s.filter fun a => t ≤ g a, w a := by
  rw [pack_div s w g t (by omega), pack_mod_pred (by omega)]
  refine Nat.mod_eq_of_lt ?_
  have : ∑ a ∈ s.filter (fun a => t ≤ g a), w a ≤ ∑ a ∈ s, w a :=
    sum_le_sum_of_subset (filter_subset _ _)
  omega

/-- Reads `n` digits in base `β₁` and writes them in base `β₂`. -/
def repack (β₁ β₂ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, M => M % β₁ + β₂ * repack β₁ β₂ n (M / β₁)

theorem repack_pack [DecidableEq α] {β₁ : ℕ} (β₂ n : ℕ) (s : Finset α) (w g : α → ℕ)
    (hg : ∀ a ∈ s, g a < n) (hw : ∑ a ∈ s, w a < β₁) :
    repack β₁ β₂ n (pack β₁ s w g) = pack β₂ s w g := by
  induction n generalizing s g with
  | zero =>
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [repack, pack]
  | succ n ih =>
    have hm := pack_mod s w g 1 hw
    have hd := pack_div s w g 1 hw
    rw [pow_one] at hm hd
    have hlow : pack β₁ (s.filter fun a => g a < 1) w g =
        pack β₂ (s.filter fun a => g a < 1) w g := by
      refine sum_congr rfl fun a ha => ?_
      have : g a = 0 := by have := (mem_filter.mp ha).2; omega
      rw [this, pow_zero, pow_zero]
    have hrec := ih (s.filter fun a => 1 ≤ g a) (fun a => g a - 1)
      (fun a ha => by
        have h := mem_filter.mp ha
        have := hg a h.1
        show g a - 1 < n
        omega)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
    rw [repack, hm, hd, hrec, hlow, pack_split β₂ s w g 1, pow_one]

theorem pack_mul (β : ℕ) (s : Finset α) (s' : Finset α') (w g : α → ℕ) (w' g' : α' → ℕ) :
    pack β s w g * pack β s' w' g' =
      pack β (s ×ˢ s') (fun p => w p.1 * w' p.2) (fun p => g p.1 + g' p.2) := by
  unfold pack
  rw [sum_mul_sum, ← sum_product']
  exact sum_congr rfl fun p _ => by rw [pow_add]; ring

theorem pack_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℕ) (s : ι → Finset α)
    (w g : ι → α → ℕ) :
    ∏ i, pack β (s i) (w i) (g i) =
      pack β (Fintype.piFinset s) (fun x => ∏ i, w i (x i)) (fun x => ∑ i, g i (x i)) := by
  unfold pack
  rw [prod_univ_sum]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, prod_pow_eq_pow_sum]

end Pack

end PackedConv

namespace TopRows

section Maclaurin

variable {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric sum of degree `k` of `x` over `s`. -/
def esym (x : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

omit [DecidableEq ι] in
theorem esym_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) : 0 ≤ esym x s k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hx i

omit [DecidableEq ι] in
theorem esym_zero (x : ι → ℝ) (s : Finset ι) : esym x s 0 = 1 := by simp [esym]

omit [DecidableEq ι] in
theorem esym_one (x : ι → ℝ) (s : Finset ι) : esym x s 1 = ∑ i ∈ s, x i := by
  simp [esym, powersetCard_one, sum_map]

theorem esym_erase_succ (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ) :
    esym x s (k + 1) = x i * esym x (s.erase i) k + esym x (s.erase i) (k + 1) := by
  have hs : s = insert i (s.erase i) := (insert_erase hi).symm
  have hni : i ∉ s.erase i := notMem_erase i s
  conv_lhs => rw [hs]
  unfold esym
  rw [powersetCard_succ_insert hni, sum_union, add_comm]
  · congr 1
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun t ht => ?_
      rw [prod_insert]
      exact fun h => hni (mem_powersetCard.mp ht |>.1 h)
    · intro t ht t' ht' h
      have h1 : i ∉ t := fun h => hni (mem_powersetCard.mp ht |>.1 h)
      have h2 : i ∉ t' := fun h => hni (mem_powersetCard.mp ht' |>.1 h)
      rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨t', _, rfl⟩ := mem_image.mp ht'
    exact hni (mem_powersetCard.mp ht |>.1 (mem_insert_self i t'))

theorem sum_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, esym x (s.erase i) k = ((#s : ℝ) - k) * esym x s k := by
  unfold esym
  rw [sum_comm' (s' := fun t => s \ t) (t' := s.powersetCard k), mul_sum]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨hts, hk⟩ := mem_powersetCard.mp ht
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hts, hk, Nat.cast_sub]
    exact hk ▸ card_le_card hts
  · intro i t
    simp only [mem_powersetCard, mem_sdiff, subset_erase]
    tauto

theorem sum_mul_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, x i * esym x (s.erase i) k = (k + 1 : ℝ) * esym x s (k + 1) := by
  unfold esym
  have hR : (k + 1 : ℝ) * ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, x i =
      ∑ t ∈ s.powersetCard (k + 1), ∑ _i ∈ t, ∏ i ∈ t, x i := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
    push_cast
    ring
  rw [hR]
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨hi, ⟨hts, hit⟩, hk⟩ := h
    exact ⟨⟨insert_subset hi hts, by rw [card_insert_of_notMem hit, hk]⟩, mem_insert_self _ _⟩
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨⟨hts, hk⟩, hi⟩ := h
    exact ⟨hts hi, ⟨(erase_subset _ _).trans hts, notMem_erase _ _⟩, by
      rw [card_erase_of_mem hi, hk]; rfl⟩
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [erase_insert h.2.1.2]
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [prod_insert h.2.1.2]

/-- The step of Maclaurin's inequality: `n (k+2) e_{k+2} ≤ (n-k-1) e_1 e_{k+1}`. -/
theorem esym_step {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
      ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) * esym x s (k + 1) := by
  set R : ℝ := ∑ i ∈ s, x i ^ 2 * esym x (s.erase i) k with hRdef
  have h1 : (∑ i ∈ s, x i) * esym x s (k + 1) = R + (k + 2) * esym x s (k + 2) := by
    rw [sum_mul, hRdef]
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [esym_erase_succ x hi k]
    ring
  have h2 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k := by
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← sum_mul_esym_erase x (s.erase i) k, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hsym : ∑ i ∈ s, ∑ j ∈ s.erase i, x j ^ 2 * esym x ((s.erase i).erase j) k =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    rw [sum_comm' (s' := fun j => s.erase j) (t' := s)]
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [erase_right_comm]
    · intro i j
      simp only [mem_erase]
      tauto
  have h3 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    have hle : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (x i ^ 2 * esym x ((s.erase i).erase j) k +
            x j ^ 2 * esym x ((s.erase i).erase j) k) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have he := esym_nonneg hx ((s.erase i).erase j) k
      nlinarith [mul_nonneg (sq_nonneg (x i - x j)) he]
    refine hle.trans (le_of_eq ?_)
    simp_rw [← sum_div, sum_add_distrib]
    rw [hsym]
    ring
  have h4 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k =
      ((#s : ℝ) - (k + 1)) * R := by
    rw [hRdef, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, sum_esym_erase, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    push_cast
    ring
  have hR : R = (∑ i ∈ s, x i) * esym x s (k + 1) - (k + 2) * esym x s (k + 2) := by linarith
  have h5 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) ≤ ((#s : ℝ) - (k + 1)) * R := by
    rw [h2, ← h4]
    exact h3
  rw [hR] at h5
  nlinarith [h5]

/-- **Maclaurin's inequality** for nonnegative reals: the mean of the products over the
`k`-subsets of `s` is at most the `k`-th power of the mean. -/
theorem esym_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    esym x s k ≤ (#s).choose k * ((∑ i ∈ s, x i) / #s) ^ k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases k with _ | k
    · simp [esym]
    · simp [esym, powersetCard_eq_empty.mpr (show #(∅ : Finset ι) < k + 1 by simp)]
  have hn : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  induction k with
  | zero => simp [esym_zero]
  | succ k ih =>
    rcases k with _ | k
    · rw [esym_one]
      simp [mul_div_cancel₀ _ hn.ne']
    · have hstep := esym_step hx s k
      rcases le_or_gt (#s) (k + 1) with hle | hlt
      · have h0 : esym x s (k + 1 + 1) = 0 := by
          unfold esym
          rw [powersetCard_eq_empty.mpr (by omega), sum_empty]
        rw [h0]
        positivity
      · have hc : ((#s).choose (k + 2) : ℝ) * (k + 2) = (#s).choose (k + 1) * ((#s : ℝ) - (k + 1)) := by
          have h := Nat.choose_succ_right_eq (#s) (k + 1)
          have h' : (((#s).choose (k + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ) =
              (((#s).choose (k + 1) * (#s - (k + 1)) : ℕ) : ℝ) := by rw [h]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le] at h'
          push_cast at h'
          linarith
        have hpos : (0 : ℝ) < (#s : ℝ) - (k + 1) := by
          have : ((k + 1 : ℕ) : ℝ) < #s := by exact_mod_cast hlt
          push_cast at this
          linarith
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have e1 : (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
            ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hpos.le hS))
        have e2 : ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) =
            (#s : ℝ) * (k + 2) * ((#s).choose (k + 2) * ((∑ i ∈ s, x i) / #s) ^ (k + 2)) := by
          have hcancel : (#s : ℝ) * ((∑ i ∈ s, x i) / #s) = ∑ i ∈ s, x i :=
            mul_div_cancel₀ _ hn.ne'
          calc ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
                ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1))
              = ((#s).choose (k + 1) * ((#s : ℝ) - (k + 1))) * (∑ i ∈ s, x i) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by ring
            _ = ((#s).choose (k + 2) * (k + 2)) * ((#s : ℝ) * ((∑ i ∈ s, x i) / #s)) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by rw [hc, hcancel]
            _ = _ := by ring
        rw [e2] at e1
        exact le_of_mul_le_mul_left e1 (by positivity)

end Maclaurin

end TopRows

namespace AkitaOffset

namespace Enc

/-! ## Signed masks and the shell -/

variable {d : ℕ}

/-- The pairing of a mask with a coefficient vector. -/
def dot (c x : Fin d → ℤ) : ℤ := ∑ i, c i * x i

/-- A signed `w`-subset of the `d` positions. Same text as `AkitaFilter.IsShell`. -/
def IsShell (w : ℕ) (c : Fin d → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #{i | c i ≠ 0} = w

instance (w : ℕ) : DecidablePred (IsShell (d := d) w) := fun c => by
  unfold IsShell
  infer_instance

/-- The full shell of signed `w`-subsets. Same text as `AkitaFilter.shell`. -/
def shell (d w : ℕ) : Finset (Fin d → ℤ) :=
  {c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ) | IsShell w c}

theorem mem_shell {w : ℕ} {c : Fin d → ℤ} : c ∈ shell d w ↔ IsShell w c := by
  unfold shell
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  simpa using h.1 i

theorem IsShell.signed {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) (σ : Equiv.Perm (Fin d))
    (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1) : IsShell w (fun q => s q * c (σ q)) := by
  refine ⟨fun q => ?_, ?_⟩
  · rcases hs q with h | h <;> rcases hc.1 (σ q) with h' | h' | h' <;> simp [h, h']
  · rw [← hc.2]
    refine card_equiv σ fun q => ?_
    simp only [mem_filter, mem_univ, true_and]
    rcases hs q with h | h <;> simp [h]

/-- A signed permutation of the coefficients. -/
def sperm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1) :
    (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun c := fun q => s (π.symm q) * c (π.symm q)
  invFun c := fun p => s p * c (π p)
  left_inv c := by
    funext p
    rcases hs p with h | h <;> simp [h]
  right_inv c := by
    funext q
    rcases hs (π.symm q) with h | h <;> simp [h]

theorem dot_sperm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1)
    (c x : Fin d → ℤ) : dot (sperm π s hs c) x = dot c (fun p => s p * x (π p)) := by
  unfold dot
  rw [← Equiv.sum_comp π]
  refine sum_congr rfl fun p _ => ?_
  simp only [sperm, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  ring

theorem isShell_sperm {w : ℕ} (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ)
    (hs : ∀ p, s p = 1 ∨ s p = -1) (c : Fin d → ℤ) :
    IsShell w (sperm π s hs c) ↔ IsShell w c := by
  constructor
  · intro h
    have h' := h.signed π s hs
    have e : (fun q => s q * sperm π s hs c (π q)) = c := (sperm π s hs).left_inv c
    rw [e] at h'
    exact h'
  · intro h
    exact h.signed π.symm (fun q => s (π.symm q)) fun q => hs _

/-- If `|y|` is a rearrangement of `|x|`, pairing with `y` over the shell is pairing with `x`. -/
theorem exists_sperm (w : ℕ) (x y : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (h : ∀ p, |y p| = |x (π p)|) :
    ∃ τ : (Fin d → ℤ) ≃ (Fin d → ℤ), (∀ c, τ c ∈ shell d w ↔ c ∈ shell d w) ∧
      ∀ c, dot (τ c) x = dot c y := by
  let s : Fin d → ℤ := fun p => if y p = x (π p) then 1 else -1
  have hs : ∀ p, s p = 1 ∨ s p = -1 := fun p => by
    by_cases hp : y p = x (π p) <;> simp [s, hp]
  refine ⟨sperm π s hs, fun c => by rw [mem_shell, mem_shell, isShell_sperm], fun c => ?_⟩
  rw [dot_sperm]
  unfold dot
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : y p = x (π p)
  · have hsp : s p = 1 := by simp [s, hp]
    show c p * (s p * x (π p)) = c p * y p
    rw [hsp, hp]
    ring
  · have hsp : s p = -1 := by simp [s, hp]
    show c p * (s p * x (π p)) = c p * y p
    rw [hsp, (abs_eq_abs.1 (h p)).resolve_left hp]
    ring

theorem sum_rows_congr {R : ℕ} (w : ℕ) (x y : Fin R → Fin d → ℤ)
    (π : Fin R → Equiv.Perm (Fin d)) (h : ∀ r p, |y r p| = |x r (π r p)|)
    (Φ : (Fin R → ℤ) → ℝ) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d w, Φ (fun r => dot (M r) (y r)) =
      ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d w, Φ (fun r => dot (M r) (x r)) := by
  choose τ hτ1 hτ2 using fun r => exists_sperm w (x r) (y r) (π r) (h r)
  refine sum_equiv (Equiv.piCongrRight τ) (fun M => ?_) fun M _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.piCongrRight_apply, Pi.map_apply]
    exact forall_congr' fun r => (hτ1 r (M r)).symm
  · congr 1
    funext r
    exact (hτ2 r (M r)).symm

/-- A sum of products over the shell, split by support. -/
theorem sum_shell_prod (w : ℕ) (f : Fin d → ℤ → ℝ) :
    ∑ c ∈ shell d w, ∏ p, f p (c p) =
      ∑ S ∈ powersetCard w (univ : Finset (Fin d)),
        ∏ p, if p ∈ S then f p 1 + f p (-1) else f p 0 := by
  have hmaps : ∀ c ∈ shell d w,
      (univ.filter fun i => c i ≠ 0) ∈ powersetCard w (univ : Finset (Fin d)) := fun c hc => by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, (mem_shell.1 hc).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun S hS => ?_
  have hfib : ((shell d w).filter fun c => (univ.filter fun i => c i ≠ 0) = S) =
      Fintype.piFinset fun p => if p ∈ S then ({1, -1} : Finset ℤ) else {0} := by
    ext c
    rw [mem_filter, mem_shell, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hc, rfl⟩ p
      by_cases hp : c p = 0
      · simp [hp]
      · have h1 : p ∈ univ.filter fun i => c i ≠ 0 := by simp [hp]
        simp only [h1, ↓reduceIte, mem_insert, mem_singleton]
        exact (hc.1 p).resolve_left hp
    · intro h
      have hval : ∀ p, (p ∈ S → c p = 1 ∨ c p = -1) ∧ (p ∉ S → c p = 0) := fun p => by
        have := h p
        by_cases hp : p ∈ S
        · simp only [hp, ↓reduceIte, mem_insert, mem_singleton] at this
          exact ⟨fun _ => this, fun h' => absurd hp h'⟩
        · simp only [hp, ↓reduceIte, mem_singleton] at this
          exact ⟨fun h' => absurd h' hp, fun _ => this⟩
      have hS' : (univ.filter fun i => c i ≠ 0) = S := by
        ext p
        rw [mem_filter]
        by_cases hp : p ∈ S
        · rcases (hval p).1 hp with h1 | h1 <;> simp [hp, h1]
        · simp [hp, (hval p).2 hp]
      refine ⟨⟨fun p => ?_, by rw [hS']; exact (mem_powersetCard.1 hS).2⟩, hS'⟩
      by_cases hp : p ∈ S
      · exact Or.inr ((hval p).1 hp)
      · exact Or.inl ((hval p).2 hp)
  rw [hfib, ← prod_univ_sum]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [hp]

/-! ## The hinge of the last row -/

/-- The majorant of `E (d + X)_+` for a symmetric `X` with `|X| ≤ 62` and `E X² ≤ 217/4`
(`orbit.md`: `d_+ + 4` at zero, `d_+ + 224λ/(8|d|)` for `0 < |d| < 62`, `d_+` beyond). -/
noncomputable def hinge (d : ℤ) : ℝ :=
  max (d : ℝ) 0 + (if d = 0 then 4 else if |d| < 62 then 217 / (32 * |(d : ℝ)|) else 0)

theorem max_add_max (d x : ℝ) :
    max (d + x) 0 + max (d - x) 0 = 2 * max d 0 + max (|x| - |d|) 0 := by
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases d with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases max_cases (d + x) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases max_cases (d - x) 0 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
    rcases max_cases d 0 with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;>
    rcases max_cases (|x| - |d|) 0 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> linarith

theorem hinge_majorant (d : ℤ) : ∃ a b : ℝ, 0 ≤ a ∧
    (∀ X : ℝ, |X| ≤ 62 → max (|X| - |(d : ℝ)|) 0 ≤ a * X ^ 2 + b) ∧
    a * (217 / 4) + b ≤ 2 * (hinge d - max (d : ℝ) 0) := by
  unfold hinge
  by_cases h0 : d = 0
  · refine ⟨1 / 16, 4, by norm_num, fun X _ => ?_, by simp [h0]; norm_num⟩
    subst h0
    have := sq_abs X
    have := abs_nonneg X
    refine max_le ?_ (by positivity)
    simp only [Int.cast_zero, abs_zero, sub_zero]
    nlinarith [sq_nonneg (|X| - 8)]
  · by_cases h1 : |d| < 62
    · have hD : (0 : ℝ) < |(d : ℝ)| := abs_pos.2 (by exact_mod_cast h0)
      refine ⟨1 / (4 * |(d : ℝ)|), 0, by positivity, fun X _ => ?_, ?_⟩
      · have := sq_abs X
        refine max_le ?_ (by positivity)
        rw [add_zero, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|X| - 2 * |(d : ℝ)|)]
      · simp only [h0, h1, ↓reduceIte, add_sub_cancel_left, add_zero]
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        field_simp
        norm_num
    · refine ⟨0, 0, le_rfl, fun X hX => ?_, by simp [h0, h1]⟩
      have hd : (62 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast not_lt.1 h1
      simp only [zero_mul, add_zero]
      exact max_le (by linarith) le_rfl

/-- The last row, averaged over a symmetric family with the second moment of `I`. -/
theorem hinge_sum {n : ℕ} (I : Finset (Fin n → ℤ)) (hneg : ∀ c ∈ I, -c ∈ I) (x : Fin n → ℤ)
    (hX : ∀ c ∈ I, |dot c x| ≤ 62)
    (h2 : ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 ≤ #I * (217 / 4)) (d : ℤ) :
    ∑ c ∈ I, max (((d + dot c x : ℤ) : ℤ) : ℝ) 0 ≤ #I * hinge d := by
  have hdn : ∀ c : Fin n → ℤ, dot (-c) x = -dot c x := fun c => by simp [dot]
  have hsym : ∑ c ∈ I, max ((d : ℝ) - (dot c x : ℤ)) 0 = ∑ c ∈ I, max ((d : ℝ) + (dot c x : ℤ)) 0 := by
    refine sum_nbij' (fun c => -c) (fun c => -c) hneg hneg (by simp) (by simp) fun c _ => ?_
    rw [hdn]
    push_cast
    ring_nf
  obtain ⟨a, b, ha, hpt, hab⟩ := hinge_majorant d
  have h3 : ∑ c ∈ I, (max ((d : ℝ) + (dot c x : ℤ)) 0 + max ((d : ℝ) - (dot c x : ℤ)) 0) ≤
      ∑ c ∈ I, (2 * max (d : ℝ) 0 + (a * ((dot c x : ℤ) : ℝ) ^ 2 + b)) := by
    refine sum_le_sum fun c hc => ?_
    rw [max_add_max]
    have : |((dot c x : ℤ) : ℝ)| ≤ 62 := by exact_mod_cast hX c hc
    linarith [hpt _ this]
  have h7 : ∑ c ∈ I, (2 * max (d : ℝ) 0 + (a * ((dot c x : ℤ) : ℝ) ^ 2 + b)) =
      #I * (2 * max (d : ℝ) 0) + a * ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 + #I * b := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_sum]
    ring
  rw [sum_add_distrib, hsym, h7] at h3
  have h4 : a * ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 ≤ a * (#I * (217 / 4)) :=
    mul_le_mul_of_nonneg_left h2 ha
  have h5 : (#I : ℝ) * (a * (217 / 4) + b) ≤ #I * (2 * (hinge d - max (d : ℝ) 0)) :=
    mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
  have h6 : ∑ c ∈ I, max (((d + dot c x : ℤ) : ℤ) : ℝ) 0 =
      ∑ c ∈ I, max ((d : ℝ) + (dot c x : ℤ)) 0 :=
    sum_congr rfl fun c _ => by push_cast; rfl
  rw [h6]
  linarith

/-! ## A convex function on a box is at most its largest vertex value -/

theorem box_le_of_vertices {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {a V : ℝ} (ha : 0 < a)
    (hV : ∀ v : ι → ℝ, (∀ i, v i = a ∨ v i = -a) → g v ≤ V) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ a) :
    g x ≤ V := by
  have key : ∀ S : Finset ι, ∀ x : ι → ℝ, (∀ i, |x i| ≤ a) →
      (∀ i, i ∉ S → x i = a ∨ x i = -a) → g x ≤ V := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun x _ h => hV x fun i => h i (notMem_empty i)
    | insert j S hj ih =>
      intro x hx h
      have hxj := abs_le.1 (hx j)
      have ht0 : 0 ≤ (x j + a) / (2 * a) := div_nonneg (by linarith) (by linarith)
      have ht1 : (x j + a) / (2 * a) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hsplit : ((x j + a) / (2 * a)) • Function.update x j a +
          (1 - (x j + a) / (2 * a)) • Function.update x j (-a) = x := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
          field_simp
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          ring
      have hup : ∀ b : ℝ, (b = a ∨ b = -a) → g (Function.update x j b) ≤ V := by
        intro b hb
        refine ih _ (fun i => ?_) fun i hi => ?_
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            rcases hb with rfl | rfl
            · rw [abs_of_pos ha]
            · rw [abs_neg, abs_of_pos ha]
          · rw [Function.update_of_ne hij]
            exact hx i
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact hb
          · rw [Function.update_of_ne hij]
            exact h i fun hmem => (mem_insert.1 hmem).elim hij hi
      have hc := hg.2 (Set.mem_univ (Function.update x j a))
        (Set.mem_univ (Function.update x j (-a))) ht0 (sub_nonneg.2 ht1) (by ring)
      rw [hsplit] at hc
      have h1 := hup a (Or.inl rfl)
      have h2 := hup (-a) (Or.inr rfl)
      simp only [smul_eq_mul] at hc
      nlinarith
  exact key univ x hx fun i hi => absurd (mem_univ i) hi

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

open PackedConv

/-! ## The law of seven shell rows at a vertex, as packed natural numbers -/

section Packed

variable {d : ℕ}

/-- The number of nonzero entries of a mask with entries in `{0, 1, -1}`. -/
def hits (c : Fin d → ℤ) : ℕ := ∑ p, (c p).natAbs

/-- The pairing of a mask with the nonnegative vector `u`, shifted by `2` per position. -/
def Vn (u : Fin d → ℕ) (c : Fin d → ℤ) : ℕ := ∑ p, (2 + c p * u p).toNat

/-- The exponent of one position: its shifted contribution, and `L` if it is hit. -/
def gcell (L a : ℕ) (e : ℤ) : ℕ := (2 + e * a).toNat + e.natAbs * L

/-- The packed law of one position whose coefficient has magnitude `a`. -/
def cellNum (β L a : ℕ) : ℕ := β ^ 2 + β ^ (2 + a + L) + β ^ (2 - a + L)

theorem cellNum_eq (β L a : ℕ) :
    cellNum β L a = pack β ({0, 1, -1} : Finset ℤ) (fun _ => 1) (gcell L a) := by
  have h0 : gcell L a 0 = 2 := by simp [gcell]
  have h1 : gcell L a 1 = 2 + a + L := by
    simp only [gcell, one_mul, Int.natAbs_one]
    omega
  have h2 : gcell L a (-1) = 2 - a + L := by
    simp only [gcell, Int.natAbs_neg, Int.natAbs_one, one_mul]
    omega
  simp only [pack, one_mul]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h0, h1, h2, cellNum]
  ring

theorem prod_cell_eq (β L : ℕ) (u : Fin d → ℕ) :
    ∏ p, cellNum β L (u p) =
      pack β (Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ)) (fun _ => 1)
        (fun c => Vn u c + hits c * L) := by
  have h := pack_pi β (fun _ : Fin d => ({0, 1, -1} : Finset ℤ)) (fun _ _ => 1)
    (fun p e => gcell L (u p) e)
  simp only [← cellNum_eq] at h
  rw [h]
  refine sum_congr rfl fun c _ => ?_
  simp [Vn, hits, gcell, sum_add_distrib, sum_mul]

theorem mem_three {e : ℤ} (h : e ∈ ({0, 1, -1} : Finset ℤ)) : e = 0 ∨ e = 1 ∨ e = -1 := by
  simpa using h

theorem Vn_le (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (c : Fin d → ℤ)
    (hc : ∀ p, c p = 0 ∨ c p = 1 ∨ c p = -1) : Vn u c ≤ 4 * d := by
  have h : ∀ p ∈ (univ : Finset (Fin d)), (2 + c p * u p).toNat ≤ 4 := fun p _ => by
    have := hu p
    rcases hc p with h | h | h <;> rw [h] <;> omega
  have := sum_le_card_nsmul univ (fun p => (2 + c p * u p).toNat) 4 h
  simpa [Vn, mul_comm] using this

theorem hits_eq (c : Fin d → ℤ) (hc : ∀ p, c p = 0 ∨ c p = 1 ∨ c p = -1) :
    hits c = #{i | c i ≠ 0} := by
  rw [card_filter]
  refine sum_congr rfl fun p _ => ?_
  rcases hc p with h | h | h <;> simp [h]

theorem Vn_cast (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (c : Fin d → ℤ)
    (hc : ∀ p, c p = 0 ∨ c p = 1 ∨ c p = -1) :
    (Vn u c : ℤ) = 2 * d + dot c (fun p => (u p : ℤ)) := by
  unfold Vn dot
  rw [Nat.cast_sum]
  have h : ∀ p ∈ (univ : Finset (Fin d)),
      (((2 + c p * u p).toNat : ℕ) : ℤ) = 2 + c p * (u p : ℤ) := fun p _ => by
    have := hu p
    rcases hc p with h | h | h <;> rw [h] <;> omega
  rw [sum_congr rfl h, sum_add_distrib]
  simp [mul_comm]

/-- The slice of a packed row at exactly `W` hits is the packed shell. -/
theorem slice_shell {β L : ℕ} (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (W : ℕ) (hL : 4 * d < L)
    (hβ : 3 ^ d < β) :
    (∏ p, cellNum β L (u p)) / β ^ (W * L) % β ^ L = pack β (shell d W) (fun _ => 1) (Vn u) := by
  have hcard : ∑ _c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ), 1 < β := by
    rw [sum_const, Fintype.card_piFinset, smul_eq_mul, mul_one]
    simpa using hβ
  rw [prod_cell_eq, pack_div _ _ _ _ hcard,
    pack_mod _ _ _ _ ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hcard)]
  refine pack_congr ?_ ?_
  · ext c
    simp only [mem_filter, Fintype.mem_piFinset, mem_shell]
    constructor
    · rintro ⟨⟨hc, h1⟩, h2⟩
      have hc' := fun p => mem_three (hc p)
      have hV := Vn_le u hu c hc'
      refine ⟨hc', ?_⟩
      rw [← hits_eq c hc']
      rcases lt_trichotomy (hits c) W with h | h | h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
    · intro h
      have hV := Vn_le u hu c h.1
      have hh := hits_eq c h.1
      rw [h.2] at hh
      rw [hh]
      refine ⟨⟨fun p => ?_, by omega⟩, by omega⟩
      rcases h.1 p with h' | h' | h' <;> simp [h']
  · intro c hc
    have hc' := (mem_shell.1 (by simpa using hc)).1
    have hh := hits_eq c hc'
    rw [(mem_shell.1 (by simpa using hc)).2] at hh
    rw [hh, Nat.add_sub_cancel]

theorem card_shell_le (W : ℕ) : #(shell d W) ≤ 3 ^ d := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp

/-- `R` independent shell rows, in base `β`. -/
theorem rows_pack {β₁ β L : ℕ} (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (W R : ℕ) (hL : 4 * d < L)
    (hβ1 : 3 ^ d < β₁) :
    repack β₁ β L ((∏ p, cellNum β₁ L (u p)) / β₁ ^ (W * L) % β₁ ^ L) ^ R =
      pack β (Fintype.piFinset fun _ : Fin R => shell d W) (fun _ => 1)
        (fun M => ∑ r, Vn u (M r)) := by
  have hre : repack β₁ β L ((∏ p, cellNum β₁ L (u p)) / β₁ ^ (W * L) % β₁ ^ L) =
      pack β (shell d W) (fun _ => 1) (Vn u) := by
    rw [slice_shell u hu W hL hβ1]
    refine repack_pack β L (shell d W) _ (Vn u)
      (fun c hc => (Vn_le u hu c (mem_shell.1 hc).1).trans_lt hL) ?_
    rw [← card_eq_sum_ones]
    exact (card_shell_le W).trans_lt hβ1
  have h := pack_pi β (fun _ : Fin R => shell d W) (fun _ _ => 1) (fun _ c => Vn u c)
  rw [prod_const, card_univ, Fintype.card_fin, ← hre] at h
  rw [h]
  exact sum_congr rfl fun M _ => by simp

/-- A weighted sum over the digits of a packed number. -/
def wsum (β : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, t, M => M % β * f t + wsum β f n (t + 1) (M / β)

theorem wsum_pack {α : Type*} [DecidableEq α] {β : ℕ} (f : ℕ → ℕ) (n : ℕ) :
    ∀ (t : ℕ) (s : Finset α) (g : α → ℕ), (∀ a ∈ s, g a < n) → #s < β →
      wsum β f n t (pack β s (fun _ => 1) g) = ∑ a ∈ s, f (t + g a) := by
  induction n with
  | zero =>
    intro t s g hg _
    have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha => absurd (hg a ha) (Nat.not_lt_zero _)
    subst hs
    simp [wsum]
  | succ n ih =>
    intro t s g hg hs
    have hw : ∑ _a ∈ s, 1 < β := by rwa [← card_eq_sum_ones]
    have hm := pack_mod s (fun _ => 1) g 1 hw
    have hd := pack_div s (fun _ => 1) g 1 hw
    rw [pow_one] at hm hd
    have hlow : pack β (s.filter fun a => g a < 1) (fun _ => 1) g = #(s.filter fun a => g a < 1) := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun a ha => ?_
      have : g a = 0 := by have := (mem_filter.mp ha).2; omega
      show 1 * β ^ g a = 1
      rw [this, pow_zero, mul_one]
    have hrec := ih (t + 1) (s.filter fun a => 1 ≤ g a) (fun a => g a - 1)
      (fun a ha => by
        have h := mem_filter.mp ha
        have := hg a h.1
        show g a - 1 < n
        omega)
      ((card_filter_le _ _).trans_lt hs)
    rw [wsum, hm, hd, hrec, hlow, ← sum_filter_add_sum_filter_not s (fun a => g a < 1)]
    congr 1
    · rw [card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      have : g a = 0 := by have := (mem_filter.mp ha).2; omega
      rw [this, one_mul, add_zero]
    · have hf : (s.filter fun a => ¬ g a < 1) = s.filter fun a => 1 ≤ g a :=
        filter_congr fun a _ => not_lt
      rw [hf]
      refine sum_congr rfl fun a ha => ?_
      have := (mem_filter.mp ha).2
      congr 1
      omega

/-- **The kernel computes weighted sums over seven shell rows.** -/
theorem sum_rows_eq {β₁ β L : ℕ} (u : Fin d → ℕ) (hu : ∀ p, u p ≤ 2) (W R : ℕ) (hL : 4 * d < L)
    (hβ1 : 3 ^ d < β₁) (hβ : (3 ^ d) ^ R < β) (f : ℕ → ℕ) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d W, f (∑ r, Vn u (M r)) =
      wsum β f (R * L + 1) 0
        (repack β₁ β L ((∏ p, cellNum β₁ L (u p)) / β₁ ^ (W * L) % β₁ ^ L) ^ R) := by
  rw [rows_pack u hu W R hL hβ1, wsum_pack f (R * L + 1) 0]
  · simp
  · intro M hM
    have h : ∀ r ∈ (univ : Finset (Fin R)), Vn u (M r) ≤ L := fun r _ =>
      ((Vn_le u hu (M r) (mem_shell.1 (Fintype.mem_piFinset.1 hM r)).1).trans_lt hL).le
    have := sum_le_card_nsmul univ (fun r => Vn u (M r)) L h
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (card_shell_le W) R).trans_lt hβ

end Packed

/- A hypothesis `c ∈ shell 128 31` is reduced by the elaborator and by a linter when it is named;
with `shell` reducible that walks the `3^128` functions of `Fintype.piFinset`. -/
attribute [irreducible] shell

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

open PackedConv

/-! ## The numbers, evaluated by the kernel

`encoding/charge.py` recomputes each literal below from `budget.encoding_bound(True)`. -/

section Numbers

/-- `∑ l < n, f l` as a recursion that the kernel evaluates. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ l ∈ range n, f l := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- `lcm (1, …, 61)`, the common denominator of the hinge. -/
def lcm61 : ℕ := 591133442051411133755680800

theorem lcm61_dvd : ∀ a, a < 62 → a ≠ 0 → lcm61 % a = 0 := by decide +kernel

/-- `32 · lcm61` times the part of the hinge beyond `d_+`, at distance `a` from the pivot. -/
def extraN (a : ℕ) : ℕ := if a = 0 then 128 * lcm61 else if a < 62 then 217 * lcm61 / a else 0

/-- `32 · lcm61 · hinge (v − H)`. -/
def hingeN (v H : ℕ) : ℕ :=
  if H ≤ v then (v - H) * (32 * lcm61) + extraN (v - H) else extraN (H - v)

/-- The weight of the value `16 · (g − 1792)` of seven rows: the hinges of the 64 upper tails
(pivot `2000 − v`, slope `1/48`) and of the 64 lower tails (pivot `2000 + v`, slope `1/49`),
times `48 · 49 · 32 · lcm61`. -/
def Ftot (g : ℕ) : ℕ :=
  49 * sumTo 64 (fun v => hingeN (16 * g) (30672 - v)) +
    48 * sumTo 64 (fun v => hingeN (16 * g) (30672 + v))

/-- The magnitudes of `pack (16, …, 16)` in units of 16: 32 singles, 48 pair sums, 48 pair
differences. -/
def uvec (p : Fin 128) : ℕ :=
  if p.val < 16 then 1 else if p.val < 64 then 2 else if p.val < 80 then 1 else 0

/-- `48 · 49 · 32 · lcm61` times the sum over `R` shell rows of weight `W` at a vertex of the 128
hinges. The packed law of one row is a product of 128 cell laws in base `β₁`; its slice at `W`
hits is rewritten in base `β` and raised to the power `R`. -/
def Fsum (β₁ β L W R : ℕ) : ℕ :=
  wsum β Ftot (R * L + 1) 0
    (repack β₁ β L
      ((cellNum β₁ L 1 ^ 32 * cellNum β₁ L 2 ^ 48 * cellNum β₁ L 0 ^ 48) / β₁ ^ (W * L) % β₁ ^ L) ^ R)

def FsumVal : ℕ := 415990284164894152238642509520398366683613386228434495808004687820107776078599910692141968800682479268449552830320648801486485706557142914634464612666701433254479838888570521886949349022145574513111369195686944494420794346132928877358890072710882970778469740734084235504601613050348953185355300864

theorem Fsum_eq : Fsum (2 ^ 203) (2 ^ 1421) 513 31 7 = FsumVal := by decide +kernel

theorem three_pow_lt : 3 ^ 128 < 2 ^ 203 := by decide +kernel

theorem three_pow_seven_lt : (3 ^ 128) ^ 7 < 2 ^ 1421 := by decide +kernel

theorem uvec_le (p : Fin 128) : uvec p ≤ 2 := by
  unfold uvec
  split_ifs <;> omega

theorem uvec_image : (univ : Finset (Fin 128)).image uvec = {1, 2, 0} := by decide +kernel

theorem uvec_count :
    #{p : Fin 128 | uvec p = 1} = 32 ∧ #{p : Fin 128 | uvec p = 2} = 48 ∧
      #{p : Fin 128 | uvec p = 0} = 48 := by decide +kernel

theorem prod_uvec (F : ℕ → ℕ) : ∏ p : Fin 128, F (uvec p) = F 1 ^ 32 * F 2 ^ 48 * F 0 ^ 48 := by
  rw [prod_comp F uvec, uvec_image, prod_insert (by decide), prod_insert (by decide),
    prod_singleton, uvec_count.1, uvec_count.2.1, uvec_count.2.2]
  ring

theorem sum_vertex_of {β₁ β L : ℕ} (W R : ℕ) (hL : 4 * 128 < L) (hβ1 : 3 ^ 128 < β₁)
    (hβ : (3 ^ 128) ^ R < β) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell 128 W, Ftot (∑ r, Vn uvec (M r)) =
      Fsum β₁ β L W R := by
  rw [sum_rows_eq uvec uvec_le W R hL hβ1 hβ Ftot, prod_uvec]
  rfl

/-- **The seven-row hinge sum at a vertex**, exactly. -/
theorem sum_vertex :
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Ftot (∑ r, Vn uvec (M r)) = FsumVal :=
  (sum_vertex_of 31 7 (by norm_num) three_pow_lt three_pow_seven_lt).trans Fsum_eq

/-- The number of signed 31-subsets of 128 positions. -/
def cardShell : ℕ := 1046949673839956231392050469602223718400

theorem choose_eq : Nat.choose 128 31 * 2 ^ 31 = cardShell := by decide +kernel

/-- The first ceiling `Hc` against the exact hinge sum. -/
theorem H_nat : 128 * 25 ^ 7 * FsumVal * 10 ^ 30 ≤
    2310314239391115540403908 * (12 ^ 7 * 64 * 48 * 49 * (32 * lcm61) * cardShell ^ 7) := by
  decide +kernel

/-- The chord of `cosh` through `32`, for `r = 5119/5000`, cleared of denominators. -/
theorem chord32 : ∀ v, v < 33 →
    32 ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ 32 * 5000 ^ 32) ≤
      v ^ 2 * (5119 ^ 32 - 5000 ^ 32) ^ 2 * (5119 ^ v * 5000 ^ v) := by decide +kernel

/-- The chord of `cosh` through `62`. -/
theorem chord62 : ∀ v, v < 63 →
    62 ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ 62 * 5000 ^ 62) ≤
      v ^ 2 * (5119 ^ 62 - 5000 ^ 62) ^ 2 * (5119 ^ v * 5000 ^ v) := by decide +kernel

/-- `5119^2112` times the sum of `r^(-n)` over the 128 thresholds `n = 1985, …, 2112`. -/
def Rn : ℕ :=
  sumTo 64 fun v => 5000 ^ (2048 - v) * 5119 ^ (64 + v) + 5000 ^ (2049 + v) * 5119 ^ (63 - v)

/-- The intercept `Cc` against its exact value. -/
theorem C_nat :
    128 * 25 ^ 7 * Rn * (8 * 3844 * (5119 ^ 62 * 5000 ^ 62) + 217 * (5119 ^ 62 - 5000 ^ 62) ^ 2) *
        10 ^ 30 ≤
      74939069741553 * (12 ^ 7 * 64 * 5119 ^ 2112 * (8 * 3844 * (5119 ^ 62 * 5000 ^ 62))) := by
  decide +kernel

/-- The slope `Mc` against its exact value. -/
theorem M_nat : (5119 ^ 32 - 5000 ^ 32) ^ 2 * 10 ^ 30 ≤
    323584740045928169205139 * (2 * (5119 ^ 32 * 5000 ^ 32) * (1024 * 7 * 128)) := by decide +kernel

/-- The second ceiling at the cut `361267` is below the first. -/
theorem cut_nat : 74939069741553 * (10 ^ 30 + 323584740045928169205139 * 361267) ^ 217 ≤
    2310314239391115540403908 * (10 ^ 30) ^ 217 := by decide +kernel

end Numbers

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

open TopRows

/-! ## The hinge and the chord of `cosh` as real numbers -/

theorem hinge_natCast (n : ℕ) :
    hinge (n : ℤ) = n + (if n = 0 then 4 else if n < 62 then 217 / (32 * (n : ℝ)) else 0) := by
  by_cases h0 : n = 0
  · subst h0
    simp [hinge]
  · have e1 : (n : ℤ) ≠ 0 := by exact_mod_cast h0
    have e3 : |((n : ℤ) : ℝ)| = n := by
      rw [Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg n)
    have e4 : max (((n : ℤ) : ℝ)) 0 = n := by
      rw [Int.cast_natCast]
      exact max_eq_left (Nat.cast_nonneg n)
    by_cases h1 : n < 62
    · have e2 : |(n : ℤ)| < 62 := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast h1
      simp only [hinge, e1, e2, h0, h1, ↓reduceIte, e3, e4]
    · have e2 : ¬ |(n : ℤ)| < 62 := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast h1
      simp only [hinge, e1, e2, h0, h1, ↓reduceIte, e4]

theorem hinge_neg_natCast (n : ℕ) (h0 : n ≠ 0) :
    hinge (-(n : ℤ)) = if n < 62 then 217 / (32 * (n : ℝ)) else 0 := by
  have e1 : -(n : ℤ) ≠ 0 := by
    rw [neg_ne_zero]
    exact_mod_cast h0
  have e3 : |((-(n : ℤ) : ℤ) : ℝ)| = n := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg]
    exact abs_of_nonneg (Nat.cast_nonneg n)
  have e4 : max (((-(n : ℤ) : ℤ) : ℝ)) 0 = 0 := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact max_eq_right (neg_nonpos.2 (Nat.cast_nonneg n))
  by_cases h1 : n < 62
  · have e2 : |(-(n : ℤ))| < 62 := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast h1
    simp only [hinge, e1, e2, h1, ↓reduceIte, e3, e4, zero_add]
  · have e2 : ¬ |(-(n : ℤ))| < 62 := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast h1
    simp only [hinge, e1, e2, h1, ↓reduceIte, e4, zero_add]

theorem extraN_cast (a : ℕ) : (extraN a : ℝ) =
    32 * lcm61 * (if a = 0 then 4 else if a < 62 then 217 / (32 * (a : ℝ)) else 0) := by
  unfold extraN
  by_cases h0 : a = 0
  · subst h0
    simp only [↓reduceIte]
    push_cast
    ring
  · by_cases h1 : a < 62
    · simp only [h0, h1, ↓reduceIte]
      have hd : a ∣ 217 * lcm61 :=
        Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (lcm61_dvd a h1 h0)) _
      have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      rw [Nat.cast_div hd ha]
      push_cast
      field_simp
    · simp [h0, h1]

theorem hingeN_cast (v H : ℕ) : (hingeN v H : ℝ) = 32 * lcm61 * hinge ((v : ℤ) - H) := by
  unfold hingeN
  by_cases h : H ≤ v
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((H + n : ℕ) : ℤ) - H = (n : ℤ) := by push_cast; ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), e, hinge_natCast, Nat.add_sub_cancel_left]
    push_cast
    rw [extraN_cast]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h)
    have e : (v : ℤ) - ((v + n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e' : v + n + 1 - v = n + 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), e, hinge_neg_natCast _ (Nat.succ_ne_zero n), e', extraN_cast]
    simp

/-- `Ftot` at the shifted value of seven rows is the scaled sum of the 128 hinges. -/
theorem Ftot_cast (g : ℕ) (D : ℤ) (hg : (g : ℤ) = D + 1792) :
    (Ftot g : ℝ) = 32 * lcm61 *
      (49 * ∑ v ∈ range 64, hinge (16 * D - (2000 - (v : ℤ))) +
        48 * ∑ v ∈ range 64, hinge (16 * D - (2000 + (v : ℤ)))) := by
  unfold Ftot
  rw [sumTo_eq, sumTo_eq]
  push_cast
  have h1 : ∀ v ∈ range 64, (hingeN (16 * g) (30672 - v) : ℝ) =
      32 * lcm61 * hinge (16 * D - (2000 - (v : ℤ))) := fun v hv => by
    have hv' := mem_range.1 hv
    rw [hingeN_cast]
    congr 2
    omega
  have h2 : ∀ v ∈ range 64, (hingeN (16 * g) (30672 + v) : ℝ) =
      32 * lcm61 * hinge (16 * D - (2000 + (v : ℤ))) := fun v _ => by
    rw [hingeN_cast]
    congr 2
    omega
  rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ← mul_sum]
  ring

/-- The Chernoff base `r = 1.0238` of `orbit.md`. -/
noncomputable def rr : ℝ := 5119 / 5000

/-- `(cosh (L log r) − 1) / L²`. -/
noncomputable def kap (L : ℕ) : ℝ := ((rr ^ L + (rr ^ L)⁻¹) / 2 - 1) / (L : ℝ) ^ 2

theorem rr_pos : 0 < rr := by unfold rr; norm_num

theorem one_le_rr : 1 ≤ rr := by unfold rr; norm_num

theorem cosh_sub_one (v : ℕ) : (rr ^ v + (rr ^ v)⁻¹) / 2 - 1 =
    ((5119 : ℝ) ^ v - 5000 ^ v) ^ 2 / (2 * (5119 ^ v * 5000 ^ v)) := by
  unfold rr
  rw [div_pow]
  field_simp
  ring

theorem kap_nonneg (L : ℕ) : 0 ≤ kap L := by
  unfold kap
  rw [cosh_sub_one]
  positivity

theorem chord_real (L : ℕ) (hL : 0 < L)
    (hnat : ∀ v, v < L + 1 →
      L ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ L * 5000 ^ L) ≤
        v ^ 2 * (5119 ^ L - 5000 ^ L) ^ 2 * (5119 ^ v * 5000 ^ v))
    (z : ℤ) (hz : |z| ≤ L) : rr ^ z + rr ^ (-z) ≤ 2 * (1 + kap L * (z : ℝ) ^ 2) := by
  obtain ⟨v, hv⟩ := Int.eq_nat_or_neg z
  have hvL : v < L + 1 := by
    rcases hv with rfl | rfl
    · rw [abs_of_nonneg (Int.natCast_nonneg v)] at hz
      omega
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg v)] at hz
      omega
  have e1 : rr ^ z + rr ^ (-z) = rr ^ v + (rr ^ v)⁻¹ := by
    rcases hv with rfl | rfl
    · rw [zpow_neg, zpow_natCast]
    · rw [neg_neg, zpow_neg, zpow_natCast, add_comm]
  have e2 : (z : ℝ) ^ 2 = (v : ℝ) ^ 2 := by
    rcases hv with rfl | rfl <;> simp
  rw [e1, e2]
  have h5 : ∀ n : ℕ, (5000 : ℕ) ^ n ≤ 5119 ^ n := fun n => Nat.pow_le_pow_left (by norm_num) n
  have hc : (L : ℝ) ^ 2 * ((5119 : ℝ) ^ v - 5000 ^ v) ^ 2 * (5119 ^ L * 5000 ^ L) ≤
      (v : ℝ) ^ 2 * ((5119 : ℝ) ^ L - 5000 ^ L) ^ 2 * (5119 ^ v * 5000 ^ v) := by
    have := (Nat.cast_le (α := ℝ)).2 (hnat v hvL)
    push_cast [Nat.cast_sub (h5 v), Nat.cast_sub (h5 L)] at this
    exact this
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have key : (rr ^ v + (rr ^ v)⁻¹) / 2 - 1 ≤ kap L * (v : ℝ) ^ 2 := by
    unfold kap
    rw [cosh_sub_one, cosh_sub_one, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith
  linarith

theorem zpow_sum' {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ ha, ih]

theorem card_shell (d w : ℕ) : (#(shell d w) : ℝ) = d.choose w * 2 ^ w := by
  have h := sum_shell_prod w (fun (_ : Fin d) (_ : ℤ) => (1 : ℝ))
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  have h2 : ∀ S ∈ powersetCard w (univ : Finset (Fin d)),
      (∏ p : Fin d, if p ∈ S then (1 + 1 : ℝ) else 1) = 2 ^ w := fun S hS => by
    rw [prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.1 hS).2]
    norm_num
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_shell_128 : (#(shell 128 31) : ℝ) = cardShell := by
  rw [card_shell, ← choose_eq]
  push_cast
  ring

/-- The arithmetic-geometric mean inequality for seven nonnegative reals, from Maclaurin. -/
theorem prod_seven_le (a : Fin 7 → ℝ) (ha : ∀ r, 0 ≤ a r) : ∏ r, a r ≤ ((∑ r, a r) / 7) ^ 7 := by
  have h := esym_le ha (univ : Finset (Fin 7)) 7
  have hp : powersetCard 7 (univ : Finset (Fin 7)) = {univ} := by
    have := powersetCard_self (univ : Finset (Fin 7))
    simpa using this
  simpa [esym, hp] using h

/-- The moment generating function of one shell row (`fullrank/retries.md`: Maclaurin and the
chord of `cosh` through 32). -/
theorem shell_mgf (y : Fin 128 → ℤ) (hy : ∀ i, |y i| ≤ 32) :
    ∑ c ∈ shell 128 31, rr ^ dot c y ≤
      #(shell 128 31) * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128) ^ 31 := by
  have h1 : ∀ c ∈ shell 128 31, rr ^ dot c y = ∏ p, rr ^ (c p * y p) := fun c _ => by
    unfold dot
    exact zpow_sum' _ rr_pos.ne' _
  rw [sum_congr rfl h1, sum_shell_prod 31 (fun p e => rr ^ (e * y p))]
  have h2 : ∀ S ∈ powersetCard 31 (univ : Finset (Fin 128)),
      (∏ p, if p ∈ S then rr ^ (1 * y p) + rr ^ (-1 * y p) else rr ^ (0 * y p)) =
        ∏ p ∈ S, (rr ^ y p + rr ^ (-y p)) := fun S _ => by
    rw [← univ_inter S, ← prod_ite_mem]
    refine prod_congr rfl fun p _ => ?_
    simp
  rw [sum_congr rfl h2]
  have hx : ∀ p, 0 ≤ rr ^ y p + rr ^ (-y p) := fun p =>
    add_nonneg (zpow_nonneg rr_pos.le _) (zpow_nonneg rr_pos.le _)
  have h3 := esym_le hx (univ : Finset (Fin 128)) 31
  unfold esym at h3
  refine h3.trans ?_
  rw [card_univ, Fintype.card_fin, card_shell]
  have h4 : ∑ p, (rr ^ y p + rr ^ (-y p)) ≤
      2 * (128 + kap 32 * ∑ i, ((y i : ℤ) : ℝ) ^ 2) := by
    have h5 : ∀ p ∈ (univ : Finset (Fin 128)),
        rr ^ y p + rr ^ (-y p) ≤ 2 * (1 + kap 32 * ((y p : ℤ) : ℝ) ^ 2) := fun p _ =>
      chord_real 32 (by norm_num) chord32 (y p) (by exact_mod_cast hy p)
    refine (sum_le_sum h5).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    simp
  have h6 : (∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ) ≤
      2 * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128) := by
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  have h7 : 0 ≤ (∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ) :=
    div_nonneg (sum_nonneg fun p _ => hx p) (by positivity)
  calc ((128 : ℕ).choose 31 : ℝ) * ((∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ)) ^ 31
      ≤ ((128 : ℕ).choose 31 : ℝ) *
          (2 * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128)) ^ 31 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 h6 31) (Nat.cast_nonneg _)
    _ = _ := by ring

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

open TopRows

/-! ## One coordinate of the response: the two ceilings -/

/-- `pack (16, …, 16)` in units of 16. -/
def uZ (p : Fin 128) : ℤ := (uvec p : ℤ)

/-- Seven rows of committed cells are dominated by the vertex: for every convex `φ`, the sum of
`φ` over seven shell masks is at most its value at the cells `pack (±16, …, ±16)`. -/
def Dominated (y : Fin 7 → Fin 128 → ℤ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ ((∑ r, dot (M r) (y r) : ℤ)) ≤
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ ((16 * ∑ r, dot (M r) uZ : ℤ))

/-- What the proof reads of the inner set `I` (`orbit.md`, "Sampling law"): it lies in the
shell, it is symmetric, it has at least `12/25` of the shell, and its second-moment matrix is at
most `(31/128)·Id`. -/
structure Facts (I : Finset (Fin 128 → ℤ)) : Prop where
  sub : I ⊆ shell 128 31
  neg : ∀ c ∈ I, -c ∈ I
  mass : 12 * #(shell 128 31) ≤ 25 * #I
  second : ∀ x : Fin 128 → ℝ,
    ∑ c ∈ I, (∑ i, x i * (c i : ℝ)) ^ 2 ≤ #I * (31 / 128) * ∑ i, x i ^ 2

/-- The response coordinate: seven rows against `y` and the last row against `x7`. -/
def Zrow (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ)
    (a : (Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) : ℤ :=
  ∑ r, dot (a.1 r) (y r) + dot a.2 x7

/-- The mask tuples in `I^7 × I` whose coordinate is at least `U`. -/
def upSet (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) (U : ℤ) :
    Finset ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) :=
  {a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I | U ≤ Zrow y x7 a}

theorem dot_neg_right {d : ℕ} (c x : Fin d → ℤ) : dot c (fun i => -x i) = -dot c x := by
  simp [dot]

theorem Zrow_neg (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ)
    (a : (Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) :
    Zrow (fun r i => -y r i) (fun i => -x7 i) a = -Zrow y x7 a := by
  simp [Zrow, dot_neg_right, add_comm]

theorem abs_dot_le (c x : Fin 128 → ℤ) (hc : c ∈ shell 128 31) (hx : ∀ i, |x i| ≤ 2) :
    |dot c x| ≤ 62 := by
  have hs := mem_shell.1 hc
  have e : ∑ i, |c i| = ((hits c : ℕ) : ℤ) := by
    unfold hits
    push_cast
    rfl
  have hh := hits_eq c hs.1
  rw [hs.2] at hh
  unfold dot
  calc |∑ i, c i * x i| ≤ ∑ i, |c i * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * 2 := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ = 62 := by
        rw [← sum_mul, e, hh]
        norm_num

section Tails

variable {I : Finset (Fin 128 → ℤ)} (hI : Facts I)

include hI

theorem last_sq (x7 : Fin 128 → ℤ) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    ∑ c ∈ I, ((dot c x7 : ℤ) : ℝ) ^ 2 ≤ #I * (217 / 4) := by
  have h := hI.second (fun i => (x7 i : ℝ))
  have e : ∀ c : Fin 128 → ℤ, (∑ i, (x7 i : ℝ) * (c i : ℝ)) = ((dot c x7 : ℤ) : ℝ) := fun c => by
    unfold dot
    push_cast
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp only [e] at h
  have hx : (∑ i, ((x7 i : ℤ) : ℝ) ^ 2) ≤ 224 := by exact_mod_cast hxs
  have h2 : (#I : ℝ) * (31 / 128) * ∑ i, ((x7 i : ℤ) : ℝ) ^ 2 ≤ #I * (31 / 128) * 224 :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

/-- **The hinge ceiling for one tail** (`orbit.md`, "The encoding charge"). -/
theorem first_tail (y : Fin 7 → Fin 128 → ℤ) (hy : Dominated y) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) (U h : ℤ) :
    ((U - h : ℤ) : ℝ) * #(upSet I y x7 U) ≤
      #I * ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        hinge (16 * ∑ r, dot (M r) uZ - h) := by
  set Φ : ℝ → ℝ := fun t => ∑ c ∈ I, max (t + ((dot c x7 - h : ℤ) : ℝ)) 0 with hΦ
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => sum_nonneg fun c _ => le_max_right _ _
  have hΦc : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    simp only [hΦ, smul_eq_mul, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have e : a * s + b * t + ((dot c x7 - h : ℤ) : ℝ) =
        a * (s + ((dot c x7 - h : ℤ) : ℝ)) + b * (t + ((dot c x7 - h : ℤ) : ℝ)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    rw [e]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have s1 : ((U - h : ℤ) : ℝ) * #(upSet I y x7 U) ≤
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, max (((Zrow y x7 a - h : ℤ)) : ℝ) 0 := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => le_max_right _ _)
    have := (mem_filter.1 ha).2
    refine le_trans ?_ (le_max_left _ _)
    exact_mod_cast sub_le_sub_right this h
  have s2 : ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I,
      max (((Zrow y x7 a - h : ℤ)) : ℝ) 0 =
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => I, Φ ((∑ r, dot (M r) (y r) : ℤ)) := by
    rw [sum_product]
    refine sum_congr rfl fun M _ => sum_congr rfl fun c _ => ?_
    congr 1
    unfold Zrow
    push_cast
    ring
  have s3 : ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => I, Φ ((∑ r, dot (M r) (y r) : ℤ)) ≤
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Φ ((∑ r, dot (M r) (y r) : ℤ)) :=
    sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset _ _ fun _ => hI.sub)
      fun M _ _ => hΦ0 _
  have s4 := hy Φ hΦc
  have s5 : ∀ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      Φ ((16 * ∑ r, dot (M r) uZ : ℤ)) ≤ #I * hinge (16 * ∑ r, dot (M r) uZ - h) := fun M _ => by
    have := hinge_sum I hI.neg x7 (fun c hc => abs_dot_le c x7 (hI.sub hc) hx2) (last_sq hI x7 hxs)
      (16 * ∑ r, dot (M r) uZ - h)
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun c _ => ?_
    congr 1
    push_cast
    ring
  calc ((U - h : ℤ) : ℝ) * #(upSet I y x7 U)
      ≤ ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Φ ((16 * ∑ r, dot (M r) uZ : ℤ)) :=
        s1.trans (s2.le.trans (s3.trans s4))
    _ ≤ ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
          #I * hinge (16 * ∑ r, dot (M r) uZ - h) := sum_le_sum s5
    _ = _ := by rw [mul_sum]

theorem last_mgf (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    ∑ c ∈ I, rr ^ dot c x7 ≤ #I * (1 + 217 / 4 * kap 62) := by
  have hsym : ∑ c ∈ I, rr ^ (-dot c x7) = ∑ c ∈ I, rr ^ dot c x7 := by
    refine sum_nbij' (fun c => -c) (fun c => -c) hI.neg hI.neg (by simp) (by simp) fun c _ => ?_
    have : dot (-c) x7 = -dot c x7 := by simp [dot]
    rw [this]
  have h1 : ∑ c ∈ I, (rr ^ dot c x7 + rr ^ (-dot c x7)) ≤
      ∑ c ∈ I, 2 * (1 + kap 62 * ((dot c x7 : ℤ) : ℝ) ^ 2) :=
    sum_le_sum fun c hc => chord_real 62 (by norm_num) chord62 _
      (by exact_mod_cast abs_dot_le c x7 (hI.sub hc) hx2)
  have h3 : ∑ c ∈ I, 2 * (1 + kap 62 * ((dot c x7 : ℤ) : ℝ) ^ 2) =
      2 * (#I + kap 62 * ∑ c ∈ I, ((dot c x7 : ℤ) : ℝ) ^ 2) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_add_distrib, hsym, h3] at h1
  have h2 := mul_le_mul_of_nonneg_left (last_sq hI x7 hxs) (kap_nonneg 62)
  linarith

/-- **The Chernoff ceiling for one tail** (`fullrank/retries.md`, "A smaller encoding charge"). -/
theorem second_tail (y : Fin 7 → Fin 128 → ℤ) (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) (U : ℤ) :
    rr ^ U * #(upSet I y x7 U) ≤
      (#(shell 128 31) : ℝ) ^ 7 * #I * (1 + 217 / 4 * kap 62) *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
  have hk := kap_nonneg 32
  have s1 : rr ^ U * #(upSet I y x7 U) ≤
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, rr ^ Zrow y x7 a := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => zpow_nonneg rr_pos.le _)
    exact zpow_le_zpow_right₀ one_le_rr (mem_filter.1 ha).2
  have s2 : ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, rr ^ Zrow y x7 a =
      (∏ r, ∑ c ∈ I, rr ^ dot c (y r)) * ∑ c ∈ I, rr ^ dot c x7 := by
    rw [prod_univ_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun M _ => sum_congr rfl fun c _ => ?_
    unfold Zrow
    rw [zpow_add₀ rr_pos.ne', zpow_sum' _ rr_pos.ne']
  have s3 : ∏ r, ∑ c ∈ I, rr ^ dot c (y r) ≤
      ∏ r : Fin 7, (#(shell 128 31) *
        (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128) ^ 31) :=
    Finset.prod_le_prod₀ (fun r _ => sum_nonneg fun c _ => zpow_nonneg rr_pos.le _) fun r _ =>
      (sum_le_sum_of_subset_of_nonneg hI.sub fun c _ _ => zpow_nonneg rr_pos.le _).trans
        (shell_mgf (y r) (hy32 r))
  have ha : ∀ r : Fin 7, 0 ≤ 1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128 := fun r => by
    have : 0 ≤ ∑ i, ((y r i : ℤ) : ℝ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    positivity
  have s4 : ∏ r : Fin 7, (#(shell 128 31) *
        (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128) ^ 31) ≤
      (#(shell 128 31) : ℝ) ^ 7 *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
    have h := prod_seven_le _ ha
    have h' : (∑ r : Fin 7, (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128)) / 7 =
        1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [h'] at h
    have h2 := pow_le_pow_left₀ (prod_nonneg fun r _ => ha r) h 31
    rw [show (217 : ℕ) = 7 * 31 by norm_num, pow_mul]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have s5 := last_mgf hI x7 hx2 hxs
  have hK : 0 ≤ (1 : ℝ) + 217 / 4 * kap 62 := by
    have := kap_nonneg 62
    positivity
  calc rr ^ U * #(upSet I y x7 U)
      ≤ (∏ r, ∑ c ∈ I, rr ^ dot c (y r)) * ∑ c ∈ I, rr ^ dot c x7 := s1.trans s2.le
    _ ≤ ((#(shell 128 31) : ℝ) ^ 7 *
          (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217) *
          (#I * (1 + 217 / 4 * kap 62)) :=
        mul_le_mul (s3.trans s4) s5 (sum_nonneg fun c _ => zpow_nonneg rr_pos.le _)
          (mul_nonneg (by positivity)
            (pow_nonneg (by
              have : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
                sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
              positivity) _))
    _ = _ := by
        generalize (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P
        ring

end Tails

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

/-! ## One coordinate with its offset: the charge of both tails -/

/-- The ceiling of one position (128 coordinates): `encoding_bound(True)`'s `hcap`, rounded up at
`10^-30`. -/
noncomputable def Hc : ℝ := 2310314239391115540403908 / 10 ^ 30

/-- The intercept `c` of the Chernoff ceiling of one position, rounded up at `10^-30`. -/
noncomputable def Cc : ℝ := 74939069741553 / 10 ^ 30

/-- The slope `m = (cosh (32 log r) − 1) / (32² · 7 · 128)`, rounded up at `10^-30`. -/
noncomputable def Mc : ℝ := 323584740045928169205139 / 10 ^ 30

/-- The mask tuples in `I^7 × I` and offsets `v − 32 ∈ [−32, 31]` for which the tested
coordinate leaves `[−2080, 2015]`. -/
def badSet (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) :
    Finset (((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × Fin 64) :=
  {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (Fin 64)) |
    ¬ (-2080 ≤ Zrow y x7 a.1 + ((a.2.val : ℤ) - 32) ∧
      Zrow y x7 a.1 + ((a.2.val : ℤ) - 32) ≤ 2015)}

theorem bad_le (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) :
    #(badSet I y x7) ≤ ∑ v ∈ range 64, (#(upSet I y x7 (2048 - (v : ℤ))) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
  unfold badSet
  rw [card_filter, sum_product_right]
  refine (sum_le_sum fun v _ => ?_).trans_eq
    (Fin.sum_univ_eq_sum_range (fun v : ℕ => #(upSet I y x7 (2048 - (v : ℤ))) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) 64)
  rw [← card_filter]
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  rw [mem_filter] at ha
  rw [mem_union]
  unfold upSet
  simp only [mem_filter, Zrow_neg]
  have h := ha.2
  dsimp only at h
  by_cases hc : 2048 - (v.val : ℤ) ≤ Zrow y x7 a
  · exact Or.inl ⟨ha.1, hc⟩
  · refine Or.inr ⟨ha.1, ?_⟩
    omega

theorem lcm61_pos : (0 : ℝ) < lcm61 := by
  unfold lcm61
  norm_num

/-- The seven-row hinge sum at a vertex as a real number. -/
theorem sum_vertex_real :
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      (49 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
        48 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) =
      FsumVal / (32 * lcm61) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) sum_vertex
  rw [Nat.cast_sum] at h
  rw [← h, sum_div]
  refine sum_congr rfl fun M hM => ?_
  have hg : ((∑ r, Vn uvec (M r) : ℕ) : ℤ) = ∑ r, dot (M r) uZ + 1792 := by
    rw [Nat.cast_sum]
    have e : ∀ r ∈ (univ : Finset (Fin 7)), ((Vn uvec (M r) : ℕ) : ℤ) = 256 + dot (M r) uZ :=
      fun r _ => by
        rw [Vn_cast uvec uvec_le (M r) (mem_shell.1 (Fintype.mem_piFinset.1 hM r)).1]
        rfl
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Ftot_cast _ _ hg]
  have := lcm61_pos
  field_simp

theorem mass_pow {I : Finset (Fin 128 → ℤ)} (hI : Facts I) :
    (12 * (cardShell : ℝ)) ^ 7 ≤ (25 * (#I : ℝ)) ^ 7 := by
  have h : (12 * (#(shell 128 31) : ℝ)) ≤ 25 * #I := by exact_mod_cast hI.mass
  rw [card_shell_128] at h
  exact pow_le_pow_left₀ (by positivity) h 7

/-- **First ceiling of one coordinate**: at most `Hc / 128`. -/
theorem coord_first {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy : Dominated y) (hyn : Dominated fun r i => -y r i) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc / 128) := by
  have hx2n : ∀ i, |(fun i => -x7 i) i| ≤ 2 := fun i => by
    rw [abs_neg]
    exact hx2 i
  have hxsn : ∑ i, (fun i => -x7 i) i ^ 2 ≤ 224 := by simpa using hxs
  have hb : (#(badSet I y x7) : ℝ) ≤ ∑ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
    have h := (Nat.cast_le (α := ℝ)).2 (bad_le I y x7)
    rw [Nat.cast_sum] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    rw [Nat.cast_add]
  have hv : ∀ v ∈ range 64, 48 * 49 * ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) ≤
      #I * ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        (49 * hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) := fun v _ => by
    have h1 := first_tail hI y hy x7 hx2 hxs (2048 - (v : ℤ)) (2000 - (v : ℤ))
    have h2 := first_tail hI (fun r i => -y r i) hyn (fun i => -x7 i) hx2n hxsn
      (2049 + (v : ℤ)) (2000 + (v : ℤ))
    have e1 : (((2048 - (v : ℤ) - (2000 - (v : ℤ)) : ℤ)) : ℝ) = 48 := by
      push_cast
      ring
    have e2 : (((2049 + (v : ℤ) - (2000 + (v : ℤ)) : ℤ)) : ℝ) = 49 := by
      push_cast
      ring
    rw [e1] at h1
    rw [e2] at h2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  have hs := (sum_le_sum hv)
  rw [← mul_sum, ← mul_sum, sum_comm] at hs
  have e3 : ∀ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      ∑ v ∈ range 64, (49 * hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) =
        49 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ))) := fun M _ => by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [sum_congr rfl e3, sum_vertex_real] at hs
  have hL := lcm61_pos
  have hi : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have hH : (128 : ℝ) * 25 ^ 7 * FsumVal * 10 ^ 30 ≤
      2310314239391115540403908 * (12 ^ 7 * 64 * 48 * 49 * (32 * lcm61) * (cardShell : ℝ) ^ 7) := by
    exact_mod_cast H_nat
  have hm := mass_pow hI
  have h1 : 48 * 49 * (#(badSet I y x7) : ℝ) * (32 * lcm61) ≤ #I * FsumVal := by
    have h0 : 48 * 49 * (#(badSet I y x7) : ℝ) ≤ #I * (FsumVal / (32 * lcm61)) :=
      (mul_le_mul_of_nonneg_left hb (by norm_num)).trans hs
    have := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 32 * lcm61)
    have e : (#I : ℝ) * (FsumVal / (32 * lcm61)) * (32 * lcm61) = #I * FsumVal := by
      field_simp
    linarith
  have h2 := mul_le_mul_of_nonneg_left hH hi
  have h3 := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ 2310314239391115540403908 * 64 * 48 * 49 * (32 * lcm61) * #I)
  have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 128 * 25 ^ 7 * 10 ^ 30)
  have hK : (0 : ℝ) < 48 * 49 * (32 * lcm61) * (128 * 25 ^ 7 * 10 ^ 30) := by positivity
  refine le_of_mul_le_mul_right ?_ hK
  unfold Hc
  generalize (#(badSet I y x7) : ℝ) = A at *
  generalize (FsumVal : ℝ) = F at *
  generalize (cardShell : ℝ) = s at *
  generalize (lcm61 : ℝ) = Λ at *
  generalize (#I : ℝ) = i at *
  linarith

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

theorem inv_pow_split (n m N : ℕ) (h : n + m = N) :
    (rr ^ n)⁻¹ = (5000 : ℝ) ^ n * 5119 ^ m / 5119 ^ N := by
  subst h
  unfold rr
  rw [div_pow, inv_div, pow_add]
  field_simp

/-- The sum of `r^(-n)` over the 128 thresholds. -/
theorem rsum_eq :
    ∑ v ∈ range 64, ((rr ^ (2048 - (v : ℤ)))⁻¹ + (rr ^ (2049 + (v : ℤ)))⁻¹) =
      (Rn : ℝ) / 5119 ^ 2112 := by
  unfold Rn
  rw [sumTo_eq, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun v hv => ?_
  have hv' := mem_range.1 hv
  have e1 : (2048 - (v : ℤ)) = ((2048 - v : ℕ) : ℤ) := by omega
  have e2 : (2049 + (v : ℤ)) = ((2049 + v : ℕ) : ℤ) := by omega
  rw [e1, e2, zpow_natCast, zpow_natCast, inv_pow_split (2048 - v) (64 + v) 2112 (by omega),
    inv_pow_split (2049 + v) (63 - v) 2112 (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [add_div]

/-- The exact slope is at most `Mc`. -/
theorem slope_le : kap 32 / (7 * 128) ≤ Mc := by
  unfold kap Mc
  rw [cosh_sub_one]
  simp only [Nat.cast_ofNat]
  have h : ((5119 : ℝ) ^ 32 - 5000 ^ 32) ^ 2 * 10 ^ 30 ≤
      323584740045928169205139 * (2 * ((5119 : ℝ) ^ 32 * 5000 ^ 32) * (1024 * 7 * 128)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (Nat.pow_le_pow_left (by norm_num : 5000 ≤ 5119) 32)] using
      (Nat.cast_le (α := ℝ)).2 M_nat
  have hA : (0 : ℝ) < 5119 ^ 32 := by positivity
  have hB : (0 : ℝ) < 5000 ^ 32 := by positivity
  generalize (5119 : ℝ) ^ 32 = A at *
  generalize (5000 : ℝ) ^ 32 = B at *
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem intercept_aux (A B a R : ℝ) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (h : 128 * 25 ^ 7 * R * (8 * 3844 * (A * B) + 217 * (A - B) ^ 2) * 10 ^ 30 ≤
      74939069741553 * (12 ^ 7 * 64 * a * (8 * 3844 * (A * B)))) :
    (1 + 217 / 4 * ((A - B) ^ 2 / (2 * (A * B)) / (62 : ℝ) ^ 2)) * (R / a) *
      (128 * 25 ^ 7 * 10 ^ 30) ≤ 74939069741553 * (12 ^ 7 * 64) := by
  have e : (1 + 217 / 4 * ((A - B) ^ 2 / (2 * (A * B)) / (62 : ℝ) ^ 2)) * (R / a) *
      (128 * 25 ^ 7 * 10 ^ 30) =
      (128 * 25 ^ 7 * R * (8 * 3844 * (A * B) + 217 * (A - B) ^ 2) * 10 ^ 30) /
        (a * (8 * 3844 * (A * B))) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- The exact intercept, with the last-row factor and the sum over the thresholds, against `Cc`. -/
theorem intercept_le :
    (1 + 217 / 4 * kap 62) * ((Rn : ℝ) / 5119 ^ 2112) * (128 * 25 ^ 7 * 10 ^ 30) ≤
      74939069741553 * (12 ^ 7 * 64) := by
  unfold kap
  rw [cosh_sub_one]
  simp only [Nat.cast_ofNat]
  exact intercept_aux _ _ _ _ (by positivity) (by positivity) (by positivity) (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_sub (Nat.pow_le_pow_left (by norm_num : 5000 ≤ 5119) 62)] using
      (Nat.cast_le (α := ℝ)).2 C_nat)

/-- **Second ceiling of one coordinate**: at most `Cc (1 + Mc e)^217 / 128`, `e` the energy of
the seven rows at the position. -/
theorem coord_second {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2)
    (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 *
      (Cc * (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 / 128) := by
  have hx2n : ∀ i, |(fun i => -x7 i) i| ≤ 2 := fun i => by
    rw [abs_neg]
    exact hx2 i
  have hxsn : ∑ i, (fun i => -x7 i) i ^ 2 ≤ 224 := by simpa using hxs
  have hy32n : ∀ r i, |(fun r i => -y r i) r i| ≤ 32 := fun r i => by
    rw [abs_neg]
    exact hy32 r i
  have en : ∑ r, ∑ i, (((fun r i => -y r i) r i : ℤ) : ℝ) ^ 2 =
      ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_congr rfl fun r _ => sum_congr rfl fun i _ => by push_cast; ring
  have he0 : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
  have hb : (#(badSet I y x7) : ℝ) ≤ ∑ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
    have h := (Nat.cast_le (α := ℝ)).2 (bad_le I y x7)
    rw [Nat.cast_sum] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    rw [Nat.cast_add]
  have hk32 := kap_nonneg 32
  have hk62 := kap_nonneg 62
  have hslope := slope_le
  have hM0 : 0 ≤ Mc := le_trans (by positivity) hslope
  have hP : (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 ≤
      (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hslope he0]) 217
  have hP0 : 0 ≤ (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
    positivity
  have hv : ∀ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) ≤
      (#(shell 128 31) : ℝ) ^ 7 * #I * (1 + 217 / 4 * kap 62) *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 *
        ((rr ^ (2048 - (v : ℤ)))⁻¹ + (rr ^ (2049 + (v : ℤ)))⁻¹) := fun v _ => by
    have h1 := second_tail hI y hy32 x7 hx2 hxs (2048 - (v : ℤ))
    have h2 := second_tail hI (fun r i => -y r i) hy32n (fun i => -x7 i) hx2n hxsn
      (2049 + (v : ℤ))
    rw [en] at h2
    rw [mul_comm] at h1 h2
    have g1 := (le_mul_inv_iff₀ (zpow_pos rr_pos (2048 - (v : ℤ)))).2 h1
    have g2 := (le_mul_inv_iff₀ (zpow_pos rr_pos (2049 + (v : ℤ)))).2 h2
    rw [mul_add]
    exact add_le_add g1 g2
  have hs := hb.trans (sum_le_sum hv)
  rw [← mul_sum, rsum_eq, card_shell_128] at hs
  have hW := intercept_le
  have hm := mass_pow hI
  have hi : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ cardShell := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (Rn : ℝ) / 5119 ^ 2112 := by positivity
  have hK0 : (0 : ℝ) ≤ 1 + 217 / 4 * kap 62 := by positivity
  have hP'0 := hP0.trans hP
  unfold Cc
  generalize (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P at *
  generalize (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P' at *
  generalize (1 + 217 / 4 * kap 62) = K at *
  generalize (Rn : ℝ) / 5119 ^ 2112 = R at *
  generalize (cardShell : ℝ) = s at *
  generalize (#I : ℝ) = i at *
  generalize (#(badSet I y x7) : ℝ) = A at *
  have t1 := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 128 * 25 ^ 7 * 10 ^ 30)
  have t2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ s ^ 7 * i * P)
  have t3 := mul_le_mul_of_nonneg_right hP
    (by positivity : (0 : ℝ) ≤ s ^ 7 * i * (74939069741553 * (12 ^ 7 * 64)))
  have t4 := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ i * P' * 74939069741553 * 64)
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 128 * 25 ^ 7 * 10 ^ 30)
  linarith

theorem cut_aux (X Y T : ℝ) (hT : 0 < T) (hY : 0 < Y)
    (h : 74939069741553 * X ≤ 2310314239391115540403908 * Y) :
    74939069741553 / T * (X / Y) ≤ 2310314239391115540403908 / T := by
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hT]
  have := mul_le_mul_of_nonneg_right h hT.le
  linarith

/-- The chord: the smaller of the two ceilings of a position is at most affine in the energy. -/
theorem chord_min (e : ℝ) (he : 0 ≤ e) :
    min Hc (Cc * (1 + Mc * e) ^ 217) ≤ Cc + (Hc - Cc) * e / 361267 ∧ Cc ≤ Hc := by
  have hM0 : 0 ≤ Mc := le_trans (by have := kap_nonneg 32; positivity) slope_le
  have hC0 : 0 ≤ Cc := by unfold Cc; positivity
  have hcut : Cc * (1 + Mc * 361267) ^ 217 ≤ Hc := by
    have e1 : 1 + Mc * 361267 =
        ((10 : ℝ) ^ 30 + 323584740045928169205139 * 361267) / 10 ^ 30 := by
      unfold Mc
      rw [add_div, div_self (by positivity), div_mul_eq_mul_div]
    rw [e1, div_pow]
    unfold Cc Hc
    exact cut_aux _ _ _ (by positivity) (by positivity) (by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] using
        (Nat.cast_le (α := ℝ)).2 cut_nat)
  have hHC : Cc ≤ Hc := by
    refine le_trans ?_ hcut
    have : (1 : ℝ) ≤ (1 + Mc * 361267) ^ 217 :=
      one_le_pow₀ (by linarith [mul_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 361267)])
    have := mul_le_mul_of_nonneg_left this hC0
    linarith
  refine ⟨?_, hHC⟩
  by_cases h : e ≤ 361267
  · refine (min_le_right _ _).trans ?_
    have ht0 : 0 ≤ e / 361267 := by positivity
    have ht1 : e / 361267 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact h
    have hc := (convexOn_pow 217).2 (x := (1 : ℝ)) (y := 1 + Mc * 361267)
      (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by positivity))
      (sub_nonneg.2 ht1) ht0 (by ring)
    have e2 : (1 - e / 361267) • (1 : ℝ) + (e / 361267) • (1 + Mc * 361267) = 1 + Mc * e := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e2] at hc
    simp only [smul_eq_mul, one_pow, mul_one] at hc
    have h3 := mul_le_mul_of_nonneg_left hc hC0
    have h4 := mul_le_mul_of_nonneg_left hcut ht0
    generalize (1 + Mc * 361267) ^ 217 = Q at *
    generalize (1 + Mc * e) ^ 217 = P at *
    have e3 : Cc + (Hc - Cc) * e / 361267 = Cc * (1 - e / 361267) + e / 361267 * Hc := by ring
    rw [e3]
    linarith
  · refine (min_le_left _ _).trans ?_
    have h1 : 1 ≤ e / 361267 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hHC)
    have e3 : Cc + (Hc - Cc) * e / 361267 = Cc + (Hc - Cc) * (e / 361267) := by ring
    rw [e3]
    linarith

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

/-! ## All coordinates of one attempt -/

/-- `ε(E)` of `orbit.md`, "Encoding charge", with the constants rounded up at `10^-30`. -/
noncomputable def eps (E : ℝ) : ℝ := min (256 * Hc) (256 * Cc + (Hc - Cc) * E / 361267)

theorem Cc_le_Hc : Cc ≤ Hc := (chord_min 0 le_rfl).2

/-- **Monotonicity in the energy threshold.** -/
theorem eps_mono {E E' : ℝ} (h : E ≤ E') : eps E ≤ eps E' := by
  have hD : 0 ≤ Hc - Cc := sub_nonneg.2 Cc_le_Hc
  refine min_le_min le_rfl ?_
  have := mul_le_mul_of_nonneg_left h hD
  have h2 : (Hc - Cc) * E / 361267 ≤ (Hc - Cc) * E' / 361267 :=
    div_le_div_of_nonneg_right this (by norm_num)
  linarith

/-- **The number of `budget.encoding_bound`**: `ε(E*_4) ≤ 0.000157056` at
`E*_4 = 24,558,997.5`. -/
theorem eps_star : eps (49117995 / 2) ≤ 0.000157056 := by
  refine (min_le_right _ _).trans ?_
  unfold Hc Cc
  norm_num

theorem eps_le_cap (E : ℝ) : eps E ≤ 0.000591441 := by
  refine (min_le_left _ _).trans ?_
  unfold Hc
  norm_num

theorem dominated_neg {y : Fin 7 → Fin 128 → ℤ} (hy : Dominated y) :
    Dominated fun r i => -y r i := by
  intro φ hφ
  have h := sum_rows_congr 31 y (fun r i => -y r i) (fun _ => 1) (fun r p => by simp)
    (fun v => φ ((∑ r, v r : ℤ)))
  exact (le_of_eq h).trans (hy φ hφ)

/-- One coordinate: the chord of the two ceilings, and the first ceiling. -/
theorem coord_chord {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy : Dominated y) (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2)
    (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 *
        ((Cc + (Hc - Cc) * (∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 361267) / 128) ∧
      (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc / 128) := by
  have he0 : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
  have h1 := coord_first hI y hy (dominated_neg hy) x7 hx2 hxs
  have h2 := coord_second hI y hy32 x7 hx2 hxs
  have h3 := (chord_min _ he0).1
  refine ⟨?_, h1⟩
  have hK : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 := by positivity
  generalize (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P at h2 h3
  rcases le_total Hc (Cc * P) with h | h
  · rw [min_eq_left h] at h3
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) hK)
  · rw [min_eq_right h] at h3
    exact h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) hK)

/-- A test of one of the offsets: the count over all offsets and the count over that offset. -/
theorem card_slice {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] (T : Finset S)
    (c : ι) (Q : S → Fin 64 → Prop) [∀ s v, Decidable (Q s v)] :
    #{a ∈ T ×ˢ (univ : Finset (ι → Fin 64)) | Q a.1 (a.2 c)} * 64 =
      #{b ∈ T ×ˢ (univ : Finset (Fin 64)) | Q b.1 b.2} * 64 ^ Fintype.card ι := by
  have h : #({a ∈ T ×ˢ (univ : Finset (ι → Fin 64)) | Q a.1 (a.2 c)} ×ˢ
        (univ : Finset (Fin 64))) =
      #({b ∈ T ×ˢ (univ : Finset (Fin 64)) | Q b.1 b.2} ×ˢ (univ : Finset (ι → Fin 64))) := by
    refine card_nbij' (fun a => ((a.1.1, a.1.2 c), Function.update a.1.2 c a.2))
      (fun b => ((b.1.1, Function.update b.2 c b.1.2), b.2 c)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true] at ha ⊢
      exact ha
    · intro b hb
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true, Function.update_self] at hb ⊢
      exact hb
    · intro a _
      simp
    · intro b _
      simp
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin] at h
  exact h

/-- The mask tuples in `I^7 × I` and offsets of all coordinates for which some tested coordinate
leaves `[−2080, 2015]`. -/
def badAll {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset (Fin 128 → ℤ))
    (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ) :
    Finset (((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (ι → Fin 64)) :=
  {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (ι → Fin 64)) |
    ∃ c, ¬ (-2080 ≤ Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ∧
      Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ≤ 2015)}

theorem mem_badAll_of {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset (Fin 128 → ℤ)}
    {y : ι → Fin 7 → Fin 128 → ℤ} {x7 : ι → Fin 128 → ℤ}
    {a : ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (ι → Fin 64)} (h1 : ∀ r, a.1.1 r ∈ I)
    (h2 : a.1.2 ∈ I) (c : ι) {z : ℤ} (hz : z = Zrow (y c) (x7 c) a.1)
    (hb : ¬ (-2080 ≤ z + (((a.2 c).val : ℤ) - 32) ∧ z + (((a.2 c).val : ℤ) - 32) ≤ 2015)) :
    a ∈ badAll I y x7 := by
  subst hz
  unfold badAll
  rw [mem_filter, mem_product, mem_product, Fintype.mem_piFinset]
  exact ⟨⟨⟨h1, h2⟩, mem_univ _⟩, c, hb⟩

theorem badAll_le {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset (Fin 128 → ℤ))
    (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ) :
    #(badAll I y x7) * 64 ≤ 64 ^ Fintype.card ι * ∑ c, #(badSet I (y c) (x7 c)) := by
  have hsub : badAll I y x7 ⊆ (univ : Finset ι).biUnion fun c =>
      {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (ι → Fin 64)) |
        ¬ (-2080 ≤ Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ∧
          Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ≤ 2015)} := by
    intro a ha
    unfold badAll at ha
    rw [mem_filter] at ha
    obtain ⟨c, hc⟩ := ha.2
    exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨ha.1, hc⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 := Nat.mul_le_mul_right 64 h1
  rw [sum_mul] at h2
  refine h2.trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_comm (64 ^ Fintype.card ι)]
  exact card_slice ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) c
    (fun s v => ¬ (-2080 ≤ Zrow (y c) (x7 c) s + ((v.val : ℤ) - 32) ∧
      Zrow (y c) (x7 c) s + ((v.val : ℤ) - 32) ≤ 2015))

/-- **The encoding charge for masks uniform on `I^8` and uniform offsets**, over `256 · 128`
coordinates whose seven-row energies add up to at most `128 E`. -/
theorem charge_total {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset (Fin 128 → ℤ)}
    (hI : Facts I) (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ)
    (hy : ∀ c, Dominated (y c)) (hy32 : ∀ c r i, |y c r i| ≤ 32) (hx2 : ∀ c i, |x7 c i| ≤ 2)
    (hxs : ∀ c, ∑ i, x7 c i ^ 2 ≤ 224) (hc : Fintype.card ι = 32768) {E : ℝ}
    (hE : ∑ c, ∑ r, ∑ i, ((y c r i : ℤ) : ℝ) ^ 2 ≤ 128 * E) :
    (#(badAll I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * (64 : ℝ) ^ Fintype.card ι * eps E := by
  have hn : (Fintype.card ι : ℝ) = 32768 := by rw [hc]; norm_num
  have hK : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 := by positivity
  have hD : 0 ≤ Hc - Cc := sub_nonneg.2 Cc_le_Hc
  have hb : (#(badAll I y x7) : ℝ) * 64 ≤
      (64 : ℝ) ^ Fintype.card ι * ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 (badAll_le I y x7)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h
    exact h
  have hch := fun c => coord_chord hI (y c) (hy c) (hy32 c) (x7 c) (hx2 c) (hxs c)
  have h1 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (256 * Hc) := by
    refine (sum_le_sum fun c _ => (hch c).2).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hn]
    ring
  have h2 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤
      (#I : ℝ) ^ 8 * 64 * (256 * Cc + (Hc - Cc) * E / 361267) := by
    have h3 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤
        ∑ c, ((#I : ℝ) ^ 8 * 64 * Cc / 128 + (#I : ℝ) ^ 8 * 64 * (Hc - Cc) / (361267 * 128) *
          ∑ r, ∑ i, ((y c r i : ℤ) : ℝ) ^ 2) :=
      sum_le_sum fun c _ => (hch c).1.trans_eq (by ring)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hn, ← mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_left hE
      (by positivity : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc - Cc) / (361267 * 128))
    refine (h3.trans (add_le_add (le_refl _) h4)).trans_eq ?_
    ring
  have h5 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * eps E := by
    unfold eps
    rcases le_total (256 * Hc) (256 * Cc + (Hc - Cc) * E / 361267) with h | h
    · rw [min_eq_left h]
      exact h1
    · rw [min_eq_right h]
      exact h2
  have hN : (0 : ℝ) ≤ (64 : ℝ) ^ Fintype.card ι := by positivity
  have h6 := mul_le_mul_of_nonneg_left h5 hN
  generalize (64 : ℝ) ^ Fintype.card ι = N at *
  generalize ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) = S at *
  generalize (#I : ℝ) ^ 8 = J at *
  nlinarith

/-! ## Domination by the vertex for cells that are linear images of bounded digits -/

theorem dot_smul16 (c u : Fin 128 → ℤ) : dot c (fun i => 16 * u i) = 16 * dot c u := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The coefficient of digit `c` in `Σ_r ⟨M r, A r · l r⟩`. -/
def rowK (A : Fin 7 → Fin 128 → Fin 128 → ℤ) (M : Fin 7 → Fin 128 → ℤ) (c : Fin 7 × Fin 128) :
    ℝ :=
  ∑ i, (M c.1 i : ℝ) * (A c.1 i c.2 : ℝ)

theorem rowK_sum (A : Fin 7 → Fin 128 → Fin 128 → ℤ) (M l : Fin 7 → Fin 128 → ℤ) :
    ∑ c, rowK A M c * ((l c.1 c.2 : ℤ) : ℝ) =
      ((∑ r, dot (M r) (fun i => ∑ n, A r i n * l r n) : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold dot rowK
  push_cast
  refine sum_congr rfl fun r _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring

/-- `orbit.md`, "First ceiling", the convexity step: if the cells are `A r · l r` with digits
`|l| ≤ 16`, and at every vertex `l ∈ {±16}` the cell is `16 uZ` up to a signed permutation, then
the seven rows are dominated by the vertex. -/
theorem dominated_of_matrix (A : Fin 7 → Fin 128 → Fin 128 → ℤ)
    (hA : ∀ l : Fin 7 → Fin 128 → ℤ, (∀ r n, l r n = 16 ∨ l r n = -16) →
      ∀ r, ∃ π : Equiv.Perm (Fin 128), ∀ i, |∑ n, A r i n * l r n| = |16 * uZ (π i)|)
    (l : Fin 7 → Fin 128 → ℤ) (hl : ∀ r n, |l r n| ≤ 16) :
    Dominated fun r i => ∑ n, A r i n * l r n := by
  intro φ hφ
  have hg : ConvexOn ℝ Set.univ fun v : Fin 7 × Fin 128 → ℝ =>
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * v c) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    show ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        φ (∑ c, rowK A M c * (a • x + b • y) c) ≤
      a • ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * x c) +
        b • ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * y c)
    rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun M _ => ?_
    have e : ∑ c, rowK A M c * (a • x + b • y) c =
        a • (∑ c, rowK A M c * x c) + b • ∑ c, rowK A M c * y c := by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [e]
    exact hφ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hV : ∀ v : Fin 7 × Fin 128 → ℝ, (∀ c, v c = 16 ∨ v c = -16) →
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * v c) ≤
        ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
          φ ((16 * ∑ r, dot (M r) uZ : ℤ)) := by
    intro v hv
    obtain ⟨l', hl', hv'⟩ : ∃ l' : Fin 7 → Fin 128 → ℤ, (∀ r n, l' r n = 16 ∨ l' r n = -16) ∧
        ∀ c : Fin 7 × Fin 128, v c = ((l' c.1 c.2 : ℤ) : ℝ) := by
      refine ⟨fun r n => if v (r, n) = 16 then 16 else -16, fun r n => ?_, fun c => ?_⟩
      · by_cases h : v (r, n) = 16 <;> simp [h]
      · rcases hv c with h | h
        · simp [h]
        · simp [h]
    choose π hπ using hA l' hl'
    have h := sum_rows_congr 31 (fun _ i => 16 * uZ i) (fun r i => ∑ n, A r i n * l' r n) π
      (fun r p => hπ r p) (fun w => φ ((∑ r, w r : ℤ)))
    have e1 : ∀ M : Fin 7 → Fin 128 → ℤ, ∑ c, rowK A M c * v c =
        ((∑ r, dot (M r) (fun i => ∑ n, A r i n * l' r n) : ℤ) : ℝ) := fun M => by
      rw [← rowK_sum]
      exact sum_congr rfl fun c _ => by rw [hv' c]
    refine (le_of_eq (sum_congr rfl fun M _ => by rw [e1 M])).trans ((le_of_eq h).trans ?_)
    refine le_of_eq (sum_congr rfl fun M _ => ?_)
    simp only [dot_smul16, mul_sum]
  have hbox := box_le_of_vertices hg (by norm_num : (0 : ℝ) < 16) hV
    (fun c => ((l c.1 c.2 : ℤ) : ℝ)) (fun c => by
      rw [← Int.cast_abs]
      exact_mod_cast hl c.1 c.2)
  refine le_trans (le_of_eq (sum_congr rfl fun M _ => ?_)) hbox
  rw [rowK_sum]

end Enc

end AkitaOffset

open scoped Classical

noncomputable section

namespace OffsetDigit

/-- Half of the base, `h = b / 2`. -/
def half (b : ℕ) : ℤ := (b / 2 : ℕ)

/-- Balanced low digit `((x + h) mod b) - h`. -/
def lowDigit (b : ℕ) (x : ℤ) : ℤ := (x + half b) % b - half b

/-- Top digit, so that `x = lowDigit b x + b * top b x`. -/
def top (b : ℕ) (x : ℤ) : ℤ := (x - lowDigit b x) / b

end OffsetDigit

namespace AkitaOffset

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

namespace C1

open OffsetDigit

/-- `q = 2^32 − 99`. -/
def q : ℕ := 4294967197

instance : NeZero q := ⟨by norm_num [q]⟩

abbrev Zq : Type := ZMod q

instance instNonemptyFinTwoPow (n : ℕ) : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩

/-- Digit `i` of the balanced base-`b` decomposition of depth `δ`. The digits below the last are
balanced low digits; the last is the remaining carry, with no bound (the extended decomposition
of completeness.md Lemma 6.4). -/
def digit (b δ : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  if i + 1 < δ then lowDigit b ((top b)^[i] x) else (top b)^[δ - 1] x

/-- L6: the integer that represents a field element before decomposition, `x` if `x ≤ T` and
`x − q` otherwise, with `T = min(T_δ, ⌊q/2⌋)` and `T_δ = Σ_{i<δ} (b/2 − 1) b^i`. -/
def fieldRep (b δ : ℕ) (v : Zq) : ℤ :=
  if (v.val : ℤ) ≤ min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) then v.val
  else (v.val : ℤ) - q

/-- The coefficient of logical digit `4t + j` in committed coordinate `p`
(`pack_tensor_base_lift_i8_digits`, mirrored by `offset/range/gen_inputs.py` `pack`). -/
def packCoef (t j p : ℕ) : ℤ :=
  if t < 16 then
    if j = 0 then (if p = t then 1 else 0)
    else (if p = t + 16 * j then 1 else 0) - (if p = t + 128 - 16 * j then 1 else 0)
  else
    if j = 0 then (if p = t + 48 then 1 else 0)
    else (if p = t + 48 + 16 * j then 1 else 0) + (if p = t + 48 - 16 * j then 1 else 0)

/-- L2: committed cell = pack(logical cell). -/
def pack (l : Fin 128 → ℤ) (p : Fin 128) : ℤ :=
  ∑ t : Fin 32, ∑ j : Fin 4,
    packCoef t j p * l ⟨4 * t.val + j.val, by have h1 := t.isLt; have h2 := j.isLt; omega⟩

/-- The product in `ℤ[X]/(X^d + 1)`. The model tests the integer response; every honest
coordinate has magnitude below `q/2`. -/
def negMul {d : ℕ} (c s : Fin d → ℤ) (k : Fin d) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if (i.val + j.val) % d = k.val then (if i.val + j.val < d then c i * s j else -(c i * s j))
    else 0

/-- The `m`-subsets of `Fin n` in the colexicographic order. -/
def colexSets (n m : ℕ) : Finset (Colex (Finset (Fin n))) :=
  (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding

/-- The subset of colexicographic rank `r`; empty when `r` is out of range. -/
def colexSet (n m r : ℕ) : Finset (Fin n) :=
  if h : r < #(colexSets n m) then ofColex ((colexSets n m).orderEmbOfFin rfl ⟨r, h⟩)
  else ∅

/-- A signed set: the sign of the `t`-th smallest position is bit `t` of `signs`. -/
def signedMask {n : ℕ} (S : Finset (Fin n)) (signs : ℕ) (i : Fin n) : ℤ :=
  if i ∈ S then (if signs.testBit #(S.filter (· < i)) then -1 else 1) else 0

/-- L11: a candidate of the 31-of-128 family. Its low 31 bits are the signs and the other bits
are the colexicographic rank of the support. -/
def mask31 (cand : ℕ) : Fin 128 → ℤ :=
  signedMask (colexSet 128 31 (cand / 2 ^ 31)) (cand % 2 ^ 31)

/-- The rank of a candidate is the rank of a support. -/
def inRange31 (cand : ℕ) : Prop := cand / 2 ^ 31 < #(colexSets 128 31)

/-- The value of a candidate mask at odd 256th root of unity number `k`. -/
def evalOdd (c : Fin 128 → ℤ) (k : Fin 128) : ℂ :=
  ∑ j : Fin 128, (c j : ℂ) * Complex.exp (Real.pi * Complex.I * ((2 * k.val + 1) * j.val : ℕ) / 128)

/-- The inner level set `I = {ρ(c) < 13 − 351·2^-48}` of `admissionlaw/orbit.md`. -/
def Inner (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ < 13 - 351 / 2 ^ 48

/-- The outer level set `O = {ρ(c) ≤ 13}`. -/
def Outer (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ ≤ 13

/-- The operator-norm filter of L4, L5 and T: any acceptance set between the two level sets.
The code's integer filter is one such set (trust boundary, PLAN.md Section 1.3). -/
structure Filter where
  acc : (Fin 128 → ℤ) → Prop
  inner : ∀ c, Inner c → acc c
  outer : ∀ c, acc c → Outer c

/-- L11 at L4, L5 and T: the masks are the first `W` accepted candidates of the pool, in order;
`none` when the pool runs out (A2). -/
def poolMasks (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    Option (Fin W → Fin 128 → ℤ) :=
  if h : W ≤ ((List.ofFn pool).filter fun c => inRange31 c.val ∧ F.acc (mask31 c.val)).length then
    some fun r => mask31
      (((List.ofFn pool).filter fun c => inRange31 c.val ∧ F.acc (mask31 c.val))[r.val]'
        (lt_of_lt_of_le r.2 h)).val
  else none

/-- The root witness: 1,024 blocks of 2,560 ring elements of dimension 2,048, each coefficient a
base-2^7 digit `val − 64 ∈ [−64, 63]`. -/
abbrev S0 : Type := Fin 1024 → Fin 2560 → Fin 2048 → Fin 128

/-- `S_1`: 110 blocks of 256 ring elements of dimension 2,048, digits `val − 4 ∈ [−4, 3]`. -/
abbrev S1 : Type := Fin 110 → Fin 256 → Fin 2048 → Fin 8

/-- `S_2`, logical cells: 30 blocks of 1,024 cells of 128 digits `val − 8 ∈ [−8, 7]`. Every
value of this type is a legal `S_2`. -/
abbrev S2 : Type := Fin 30 → Fin 1024 → Fin 128 → Fin 16

/-- The values a stage input from `S_3` on holds: `nR` response ring elements (the tested value
`y = z + o`), `nF` field ring elements and `nB` field scalars with binary digits. -/
structure Wit (nR nF nB : ℕ) where
  y : Fin nR → Fin 128 → ℤ
  fld : Fin nF → Fin 128 → Zq
  bin : Fin nB → Zq

/-- The stage inputs. `St 7` is the kept terminal response. -/
def St : ℕ → Type
  | 0 => S0
  | 1 => S1
  | 2 => S2
  | 3 => Wit 1024 (30 + 300) (384 + 384)
  | 4 => Wit 512 (12 + 96) (384 + 384)
  | 5 => Wit 256 (8 + 56) (0 + 0)
  | 6 => Wit 128 (7 + 56) (0 + 0)
  | _ => Fin 128 → Fin 128 → ℤ

/-- Response base and depth, field (opening) base and depth of a stage input. -/
structure Lay where
  br : ℕ
  dr : ℕ
  bf : ℕ
  df : ℕ

/-- Logical weights: `PᵀP = diag(w)`. -/
def wLog (j : ℕ) : ℤ := if j % 4 = 0 then 1 else 2

/-- `S_4`: two base-32 digits of `y_3`, seven base-32 field digits. -/
def lay4 : Lay := ⟨32, 2, 32, 7⟩

/-- L4, L5, L7 to L10: logical cell `n` of a stage input. Response element `m` fills cells
`m·dr + d` with its digit `d`; then field element `f` fills `df` cells with its digits; then
`nBc` binary cells; then zero cells. `bl` says which bit of which scalar a binary cell
coefficient holds. -/
def cells (L : Lay) {nR nF nB nBc : ℕ} (bl : Fin nBc × Fin 128 → Fin nB × Fin 32)
    (S : Wit nR nF nB) (n : ℕ) (j : Fin 128) : ℤ :=
  if h : n < nR * L.dr then
    digit L.br L.dr (S.y ⟨n / L.dr, Nat.div_lt_of_lt_mul (Nat.mul_comm nR L.dr ▸ h)⟩ j) (n % L.dr)
  else if h2 : n - nR * L.dr < nF * L.df then
    digit L.bf L.df (fieldRep L.bf L.df
      (S.fld ⟨(n - nR * L.dr) / L.df, Nat.div_lt_of_lt_mul (Nat.mul_comm nF L.df ▸ h2)⟩ j))
      ((n - nR * L.dr) % L.df)
  else if h3 : n - nR * L.dr - nF * L.df < nBc then
    digit 2 32 (fieldRep 2 32 (S.bin (bl (⟨n - nR * L.dr - nF * L.df, h3⟩, j)).1))
      (bl (⟨n - nR * L.dr - nF * L.df, h3⟩, j)).2.val
  else 0

/-- L1: the fold `z[p] = Σ_r c_r · pack(S[r·P + p])` in `ℤ[X]/(X^128 + 1)`. -/
def foldZ {R P : ℕ} (masks : Fin R → Fin 128 → ℤ) (c : ℕ → Fin 128 → ℤ) (p : Fin P) :
    Fin 128 → ℤ :=
  fun k => ∑ r : Fin R, negMul (masks r) (pack (c (r.val * P + p.val))) k

/-- The physical energy `E(S) = Σ ‖pack(cell)‖²` of the first `n` cells. -/
def energy (n : ℕ) (c : ℕ → Fin 128 → ℤ) : ℝ :=
  ((∑ m ∈ range n, ∑ j : Fin 128, pack (c m) j ^ 2 : ℤ) : ℝ)

def normSq {P : ℕ} (z : Fin P → Fin 128 → ℤ) : ℤ := ∑ p, ∑ k, z p k ^ 2

/-- (A3): every coordinate of the tested value lies in the admitted interval. -/
def InRange {P d : ℕ} (lo hi : ℤ) (y : Fin P → Fin d → ℤ) : Prop :=
  ∀ p k, lo ≤ y p k ∧ y p k ≤ hi

/-- The other answers of one attempt (L11): the challenge message, as candidates of 128, 129
and 130 bits, and at L2 to L5 the response offset, one byte per coordinate reduced to the
window (E0: 256, 32, 64 and 64 values). -/
def At : ℕ → Type
  | 0 => Fin 1024 → Fin (2 ^ 128)
  | 1 => Fin 110 → Fin (2 ^ 129)
  | 2 => (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)
  | 3 => (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)
  | 4 => (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)
  | 5 => (Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)
  | _ => Fin 151 → Fin (2 ^ 130)

instance fAt : ∀ h, Fintype (At h)
  | 0 => inferInstanceAs (Fintype (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Fintype (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Fintype ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Fintype ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Fintype ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Fintype ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Fintype (Fin 151 → Fin (2 ^ 130)))

instance nAt : ∀ h, Nonempty (At h)
  | 0 => inferInstanceAs (Nonempty (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Nonempty (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Nonempty ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Nonempty ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Nonempty ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Nonempty ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Nonempty (Fin 151 → Fin (2 ^ 130)))

/-- The L4 response for masks `m`. -/
def z4 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (m : Fin 8 → Fin 128 → ℤ) : Fin 256 → Fin 128 → ℤ :=
  foldZ m (cells lay4 bl s)

/-- The layouts of the binary cells: bijections between cell coefficients and scalar bits. -/
abbrev BinLay : Type := Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32

/-- `E(S_4)`: the physical energy of the 8 × 256 cells of `S_4`. -/
def E4 (bl : BinLay) (s : St 4) : ℝ := energy 2048 (cells lay4 bl s)

/-- `S_4` is legal: the L3 range test passed on its response part. -/
def Legal4 (s : St 4) : Prop := InRange (-528) 495 s.y

/-- Definition A at L4 without (A1): the pool gives 8 masks (A2), the cap holds (A4) and the
tested value is in range (A3). -/
def adm4 (F : Filter) (bl : BinLay) (s : St 4) (a : At 4) : Prop :=
  ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197 ∧
    InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))

variable {b : ℕ}

theorem top_eq (hb0 : 0 < b) (y : ℤ) : top b y = (y + half b) / b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb0.ne'
  unfold top lowDigit
  rw [show y - ((y + half b) % b - half b) = b * ((y + half b) / b) by
    have := Int.emod_add_mul_ediv (y + half b) b
    linarith]
  exact Int.mul_ediv_cancel_left _ hb'

theorem fieldRep_bound (b δ : ℕ) (v : Zq) :
    -4294967296 ≤ fieldRep b δ v ∧ fieldRep b δ v ≤ 4294967296 := by
  have h : v.val < 4294967197 := ZMod.val_lt v
  have hq : ((q : ℕ) : ℤ) = 4294967197 := by norm_num [q]
  unfold fieldRep
  rw [hq]
  split_ifs <;> constructor <;> omega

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

/-- The packing coefficient of logical digit `a` in committed coordinate `p`. -/
def pc (a p : Fin 128) : ℤ := packCoef (a.val / 4) (a.val % 4) p.val

theorem pack_eq (l : Fin 128 → ℤ) (p : Fin 128) : pack l p = ∑ a : Fin 128, pc a p * l a := by
  unfold pack pc
  rw [← (finProdFinEquiv (m := 32) (n := 4)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  have ht := t.isLt
  have hj := j.isLt
  have h1 : (j.val + 4 * t.val) / 4 = t.val := by omega
  have h2 : (j.val + 4 * t.val) % 4 = j.val := by omega
  have h3 : (finProdFinEquiv (t, j) : Fin (32 * 4)) = (⟨4 * t.val + j.val, by omega⟩ : Fin 128) :=
    Fin.ext (by simp [finProdFinEquiv]; omega)
  rw [h3]
  simp only [h1, h2, show 4 * t.val + j.val = j.val + 4 * t.val by omega]

/-- The first committed coordinate that reads logical digit `a`. -/
def pos1 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + 16 * (a.val % 4) else a.val / 4 + 48 + 16 * (a.val % 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second committed coordinate that reads logical digit `a`; equal to the first when
`a % 4 = 0`. -/
def pos2 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + (128 - 16 * (a.val % 4)) % 128
      else a.val / 4 + 48 - 16 * (a.val % 4)) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_supp : ∀ a p : Fin 128, p = pos1 a ∨ p = pos2 a ∨ pc a p = 0 := by decide +kernel

theorem pc_gram_supp : ∀ a b : Fin 128,
    pc a (pos1 a) * pc b (pos1 a) + (if pos2 a = pos1 a then 0 else pc a (pos2 a) * pc b (pos2 a))
      = if a = b then wLog a.val else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)`: the columns of the packing map are orthogonal with squared norms `wLog`. -/
theorem pc_gram (a b : Fin 128) :
    ∑ p : Fin 128, pc a p * pc b p = if a = b then wLog a.val else 0 := by
  rw [← pc_gram_supp a b]
  by_cases h : pos2 a = pos1 a
  · simp only [h, ↓reduceIte, add_zero]
    refine Fintype.sum_eq_single (pos1 a) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp
    · exact absurd (h1.trans h) hp
    · rw [h1, zero_mul]
  · simp only [h, ↓reduceIte]
    refine Fintype.sum_eq_add (pos1 a) (pos2 a) (Ne.symm h) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp.1
    · exact absurd h1 hp.2
    · rw [h1, zero_mul]

/-- Every committed coordinate reads at most two logical digits, each with coefficient `±1`. -/
theorem pc_abs : ∀ p : Fin 128, ∑ a : Fin 128, |pc a p| ≤ 2 := by
  decide +kernel

/-- The energy of one cell in logical digits: `‖pack l‖² = Σ w_a l_a²`. -/
theorem pack_sq_sum (l : Fin 128 → ℤ) :
    ∑ p, pack l p ^ 2 = ∑ a : Fin 128, wLog a.val * l a ^ 2 := by
  simp only [pack_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ p, pc a p * l a * (pc b p * l b)
      = (if a = b then wLog a.val else 0) * (l a * l b) := by
    intro b
    rw [← pc_gram a b, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

theorem pack_abs_le {l : Fin 128 → ℤ} {B : ℤ} (h : ∀ a, |l a| ≤ B) (p : Fin 128) :
    |pack l p| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  rw [pack_eq]
  calc |∑ a : Fin 128, pc a p * l a| ≤ ∑ a : Fin 128, |pc a p * l a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 128, |pc a p| * B := sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)
    _ = (∑ a : Fin 128, |pc a p|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (pc_abs p) hB

theorem wLog_sum : ∑ a : Fin 128, wLog a.val = 224 := by decide +kernel

theorem wLog_nonneg (j : ℕ) : 0 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem lowDigit2_sq (y : ℤ) : lowDigit 2 y ^ 2 ≤ 1 := by
  have h : lowDigit 2 y = (y + 1) % 2 - 1 := rfl
  rcases Int.emod_two_eq_zero_or_one (y + 1) with h1 | h1 <;> rw [h, h1] <;> norm_num

theorem top2_bounds {N y : ℤ} (hlo : -(2 * N - 1) ≤ y) (hhi : y ≤ 0) :
    -(N - 1) ≤ top 2 y ∧ top 2 y ≤ 0 := by
  have h : top 2 y = (y + 1) / 2 := top_eq (by norm_num) y
  rw [h]
  constructor <;> omega

theorem top2_iter (k : ℕ) : ∀ {N y : ℤ}, -(2 ^ k * N - 1) ≤ y → y ≤ 0 →
    -(N - 1) ≤ (top 2)^[k] y ∧ (top 2)^[k] y ≤ 0 := by
  induction k with
  | zero =>
    intro N y h1 h2
    simp only [pow_zero, one_mul] at h1
    exact ⟨h1, h2⟩
  | succ k ih =>
    intro N y h1 h2
    rw [Function.iterate_succ_apply]
    have h := top2_bounds (N := 2 ^ k * N) (y := y) (by rw [pow_succ] at h1; linarith) h2
    exact ih h.1 h.2

theorem fieldRep2_bounds (v : Zq) :
    -(2 ^ 31 * 2 - 1) ≤ fieldRep 2 32 v ∧ fieldRep 2 32 v ≤ 0 := by
  have hv := ZMod.val_lt v
  have hq : (q : ℤ) = 4294967197 := rfl
  have hq2 : ((q / 2 : ℕ) : ℤ) = 2147483598 := rfl
  have hs : ∑ i ∈ range 32, (half 2 - 1) * ((2 : ℕ) : ℤ) ^ i = 0 := by
    have h0 : half 2 - 1 = 0 := rfl
    simp [h0]
  unfold fieldRep
  rw [hs, hq2]
  split_ifs with h
  · have := min_le_left (0 : ℤ) 2147483598
    constructor <;> omega
  · constructor <;> omega

theorem bin_digit_sq (v : Zq) (i : ℕ) : digit 2 32 (fieldRep 2 32 v) i ^ 2 ≤ 1 := by
  unfold digit
  split_ifs
  · exact lowDigit2_sq _
  · have h := fieldRep2_bounds v
    have h2 := top2_iter 31 (N := 2) h.1 h.2
    show ((top 2)^[31] (fieldRep 2 32 v)) ^ 2 ≤ 1
    nlinarith [h2.1, h2.2]

theorem sum_range_mul' (f : ℕ → ℤ) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n * k), f m = ∑ p ∈ range n, ∑ d ∈ range k, f (p * k + d)
  | 0 => by simp
  | n + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_range_mul' f k n]

section Cells4

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 512 (12 + 96) (384 + 384))

theorem cells4_resp (p : Fin 512) (d : ℕ) (hd : d < 2) (k : Fin 128) :
    cells lay4 bl S (p.val * 2 + d) k = digit 32 2 (S.y p k) d := by
  have hp := p.isLt
  have h0 : p.val * 2 + d < 512 * 2 := by omega
  have h1 : (p.val * 2 + d) / 2 = p.val := by omega
  have h2 : (p.val * 2 + d) % 2 = d := by omega
  simp only [cells, lay4, h0, ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_field (f : Fin (12 + 96)) (d : ℕ) (hd : d < 7) (k : Fin 128) :
    cells lay4 bl S (512 * 2 + (f.val * 7 + d)) k
      = digit 32 7 (fieldRep 32 7 (S.fld f k)) d := by
  have hf := f.isLt
  have h0 : ¬ 512 * 2 + (f.val * 7 + d) < 512 * 2 := by omega
  have h0' : 512 * 2 + (f.val * 7 + d) - 512 * 2 < (12 + 96) * 7 := by omega
  have h1 : (512 * 2 + (f.val * 7 + d) - 512 * 2) / 7 = f.val := by omega
  have h2 : (512 * 2 + (f.val * 7 + d) - 512 * 2) % 7 = d := by omega
  simp only [cells, lay4, h0, h0', ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_bin_sq (n : ℕ) (hn : 1780 ≤ n) (k : Fin 128) : cells lay4 bl S n k ^ 2 ≤ 1 := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay4]; omega)
  · exact absurd b (by simp only [lay4]; omega)
  · exact bin_digit_sq _ _
  · norm_num

end Cells4

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The packing map at a vertex, and the shift of the ring product -/

theorem itePos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteNeg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- The first logical digit that committed coordinate `p` reads. -/
def a1 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val < 16 then 4 * p.val else if p.val < 64 then 4 * (p.val % 16) + p.val / 16
      else if p.val < 80 then 4 * (p.val - 48) else 4 * (p.val % 16) + (8 - p.val / 16)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second logical digit that committed coordinate `p` reads, when it reads two. -/
def a2 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val < 16 then 4 * p.val + 1
      else if p.val < 64 then 4 * (p.val % 16 + 16) + (4 - p.val / 16)
      else if p.val < 80 then 4 * (p.val - 48) + 1
      else 4 * (p.val % 16 + 16) + (p.val / 16 - 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

def e1 (p : Fin 128) : ℤ := if 80 ≤ p.val then -1 else 1

def e2 (p : Fin 128) : ℤ := if p.val < 16 ∨ (64 ≤ p.val ∧ p.val < 80) then 0 else 1

/-- The committed coordinate that reads the same two digits as `p` with the other sign pattern
(`orbit.md`: "the conjugate pair"). -/
def th (p : Fin 128) : Fin 128 :=
  ⟨(if 16 ≤ p.val ∧ p.val < 64 ∨ 80 ≤ p.val then p.val % 16 + 16 * (8 - p.val / 16)
      else p.val) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_two : ∀ a p : Fin 128,
    pc a p = (if a = a1 p then e1 p else 0) + (if a = a2 p then e2 p else 0) := by
  decide +kernel

theorem pair_geo : ∀ p : Fin 128, th (th p) = p ∧ a1 (th p) = a1 p ∧ a2 (th p) = a2 p ∧
    (e2 p = 0 → th p = p ∧ uvec p = 1 ∧ e1 p = 1) ∧
    (e2 p ≠ 0 → e2 p = 1 ∧ e2 (th p) = 1 ∧ e1 (th p) = -e1 p ∧ (e1 p = 1 ∨ e1 p = -1) ∧
      ((uvec p = 2 ∧ uvec (th p) = 0) ∨ (uvec p = 0 ∧ uvec (th p) = 2))) := by
  decide +kernel

theorem pack_two (l : Fin 128 → ℤ) (p : Fin 128) :
    pack l p = e1 p * l (a1 p) + e2 p * l (a2 p) := by
  rw [pack_eq]
  simp only [pc_two, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]

theorem vert_aux {e x y : ℤ} (he : e = 1 ∨ e = -1) (hx : x = 16 ∨ x = -16)
    (hy : y = 16 ∨ y = -16) :
    (|e * x + y| = 32 ∧ -e * x + y = 0) ∨ (e * x + y = 0 ∧ |-e * x + y| = 32) := by
  rcases he with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- At a vertex `l ∈ {±16}^128` the committed cell is `16 uZ` up to a permutation and signs. -/
theorem pack_vertex (l : Fin 128 → ℤ) (hl : ∀ n, l n = 16 ∨ l n = -16) :
    ∃ π : Equiv.Perm (Fin 128), ∀ p, |pack l p| = 16 * uZ (π p) := by
  have key : ∀ p, e2 p ≠ 0 →
      (|pack l p| = 32 ∧ pack l (th p) = 0) ∨ (pack l p = 0 ∧ |pack l (th p)| = 32) := by
    intro p hp
    obtain ⟨-, h1, h2, -, h3⟩ := pair_geo p
    obtain ⟨h4, h5, h6, h7, -⟩ := h3 hp
    rw [pack_two l p, pack_two l (th p), h1, h2, h4, h5, h6, one_mul]
    exact vert_aux h7 (hl _) (hl _)
  let f : Fin 128 → Fin 128 := fun p =>
    if e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2) then th p else p
  have hf : Function.Involutive f := by
    intro p
    by_cases hp : e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2)
    · obtain ⟨h0, -, -, -, h3⟩ := pair_geo p
      obtain ⟨-, h5, -, -, h8⟩ := h3 hp.1
      have hq : e2 (th p) ≠ 0 ∧ (pack l (th p) = 0 ↔ uvec (th p) = 2) := by
        refine ⟨by rw [h5]; norm_num, ?_⟩
        rcases key p hp.1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · have := hp.2.2 u1
          rw [this] at k1
          norm_num at k1
        · simp [k2, u2]
        · rw [k1, u1] at hp
          rw [u2]
          have : pack l (th p) ≠ 0 := fun h => by
            rw [h] at k2
            norm_num at k2
          simp [this]
        · have := hp.2.1 k1
          omega
      show f (f p) = p
      have e : f p = th p := itePos hp _ _
      rw [e]
      show (if e2 (th p) ≠ 0 ∧ (pack l (th p) = 0 ↔ uvec (th p) = 2) then th (th p) else th p) = p
      rw [itePos hq _ _, h0]
    · show f (f p) = p
      have e : f p = p := iteNeg hp _ _
      rw [e, e]
  refine ⟨hf.toPerm f, fun p => ?_⟩
  show |pack l p| = 16 * uZ (f p)
  unfold uZ
  obtain ⟨-, -, -, h2, h3⟩ := pair_geo p
  by_cases h0 : e2 p = 0
  · obtain ⟨-, hu, he⟩ := h2 h0
    have e : f p = p := iteNeg (fun h => h.1 h0) _ _
    rw [e, hu, pack_two, h0, he]
    rcases hl (a1 p) with h | h <;> rw [h] <;> norm_num
  · obtain ⟨-, -, -, -, h8⟩ := h3 h0
    by_cases hp : e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2)
    · have e : f p = th p := itePos hp _ _
      rw [e]
      rcases key p h0 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · have := hp.2.2 u1
        rw [this] at k1
        norm_num at k1
      · rw [k1, u2]
        norm_num
      · rw [k1, u2]
        norm_num
      · have := hp.2.1 k1
        omega
    · have e : f p = p := iteNeg hp _ _
      rw [e]
      rcases key p h0 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · rw [k1, u1]
        norm_num
      · exact absurd ⟨h0, fun h => by rw [h] at k1; norm_num at k1, fun h => by omega⟩ hp
      · exact absurd ⟨h0, fun _ => u1, fun _ => k1⟩ hp
      · rw [k1, u1]
        norm_num

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The shift is a signed permutation of the cell -/

def sig (k i : Fin 128) : Fin 128 := ⟨(k.val + 128 - i.val) % 128, Nat.mod_lt _ (by norm_num)⟩

def sg (k i : Fin 128) : ℤ := if i.val ≤ k.val then 1 else -1

theorem shiftT_eq (s : Fin 128 → ℤ) (i k : Fin 128) : shiftT s i k = sg k i * s (sig k i) := by
  have hi := i.isLt
  have hk := k.isLt
  unfold shiftT
  rw [Fintype.sum_eq_single (sig k i)]
  · have h1 : (i.val + (sig k i).val) % 128 = k.val := by
      show (i.val + (k.val + 128 - i.val) % 128) % 128 = k.val
      omega
    rw [itePos h1]
    unfold sg
    by_cases h : i.val ≤ k.val
    · have h2 : i.val + (sig k i).val < 128 := by
        show i.val + (k.val + 128 - i.val) % 128 < 128
        omega
      rw [itePos h2, itePos h, one_mul]
    · have h2 : ¬ i.val + (sig k i).val < 128 := by
        show ¬ i.val + (k.val + 128 - i.val) % 128 < 128
        omega
      rw [iteNeg h2, iteNeg h]
      ring
  · intro j hj
    refine iteNeg (fun h => hj (Fin.ext ?_)) _ _
    show j.val = (k.val + 128 - i.val) % 128
    have := j.isLt
    omega

theorem sig_invol (k : Fin 128) : Function.Involutive (sig k) := fun i =>
  Fin.ext (by
    show (k.val + 128 - (k.val + 128 - i.val) % 128) % 128 = i.val
    have := i.isLt
    have := k.isLt
    omega)

/-- The matrix of `l ↦ (i ↦ shiftT (pack l) i k)`. -/
def Ak (k i n : Fin 128) : ℤ := sg k i * pc n (sig k i)

theorem cell_eq (k : Fin 128) (l : Fin 128 → ℤ) (i : Fin 128) :
    shiftT (pack l) i k = ∑ n, Ak k i n * l n := by
  rw [shiftT_eq, pack_eq, mul_sum]
  exact sum_congr rfl fun n _ => by
    unfold Ak
    ring

theorem abs_cell (k : Fin 128) (l : Fin 128 → ℤ) (i : Fin 128) :
    |shiftT (pack l) i k| = |pack l (sig k i)| := by
  rw [shiftT_eq, abs_mul]
  unfold sg
  split_ifs <;> simp

theorem cell_sq_sum (k : Fin 128) (l : Fin 128 → ℤ) :
    ∑ i, shiftT (pack l) i k ^ 2 = ∑ p, pack l p ^ 2 := by
  have h : ∀ i, shiftT (pack l) i k ^ 2 = pack l (sig k i) ^ 2 := fun i => by
    rw [← sq_abs, abs_cell, sq_abs]
  simp only [h]
  exact Equiv.sum_comp (sig_invol k).toPerm fun p => pack l p ^ 2

/-- `orbit.md`, "First ceiling": seven cells with logical digits in `[−16, 16]`, shifted, are
dominated by the vertex. -/
theorem cells_dominated (k : Fin 128) (l : Fin 7 → Fin 128 → ℤ) (hl : ∀ r n, |l r n| ≤ 16) :
    Dominated fun r i => shiftT (pack (l r)) i k := by
  have e : (fun r i => shiftT (pack (l r)) i k) = fun r i => ∑ n, Ak k i n * l r n :=
    funext fun r => funext fun i => cell_eq k (l r) i
  rw [e]
  refine dominated_of_matrix (fun _ => Ak k) (fun l' hl' r => ?_) l hl
  obtain ⟨π, hπ⟩ := pack_vertex (l' r) (hl' r)
  refine ⟨(sig_invol k).toPerm.trans π, fun i => ?_⟩
  rw [← cell_eq, abs_cell, hπ]
  show 16 * uZ (π (sig k i)) = |16 * uZ (π (sig k i))|
  rw [abs_of_nonneg]
  unfold uZ
  positivity

/-! ## The digits of a legal `S_4` -/

theorem lowDigit32_abs (x : ℤ) : |lowDigit 32 x| ≤ 16 := by
  have h : lowDigit 32 x = (x + 16) % 32 - 16 := rfl
  rw [h, abs_le]
  constructor <;> omega

theorem half_32 : half 32 = 16 := rfl

theorem top32_bound {x B B' : ℤ} (h : -B ≤ x ∧ x ≤ B) (hB : B + 16 ≤ 32 * B') :
    -B' ≤ top 32 x ∧ top 32 x ≤ B' := by
  rw [top_eq (by norm_num), half_32]
  push_cast
  constructor <;> omega

theorem top6_abs {x : ℤ} (h : -4294967296 ≤ x ∧ x ≤ 4294967296) : |(top 32)^[6] x| ≤ 16 := by
  have h1 := top32_bound h (B' := 134217729) (by norm_num)
  have h2 := top32_bound h1 (B' := 4194305) (by norm_num)
  have h3 := top32_bound h2 (B' := 131073) (by norm_num)
  have h4 := top32_bound h3 (B' := 4097) (by norm_num)
  have h5 := top32_bound h4 (B' := 129) (by norm_num)
  have h6 := top32_bound h5 (B' := 5) (by norm_num)
  show |top 32 (top 32 (top 32 (top 32 (top 32 (top 32 x)))))| ≤ 16
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

theorem digit7_abs (v : Zq) (d : ℕ) : |digit 32 7 (fieldRep 32 7 v) d| ≤ 16 := by
  unfold digit
  split_ifs
  · exact lowDigit32_abs _
  · exact top6_abs (fieldRep_bound 32 7 v)

theorem abs_le_one_of_sq {x : ℤ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Rows 0 to 6 of a legal `S_4` (response digits, field digits, the first binary cells) have
logical digits in `[−16, 16]`. -/
theorem cells4_abs (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (hs : Legal4 s) (n : ℕ) (j : Fin 128) : |cells lay4 bl s n j| ≤ 16 := by
  by_cases h1 : n < 1024
  · obtain ⟨m, hm, e, he, rfl⟩ : ∃ m < 512, ∃ e < 2, n = m * 2 + e :=
      ⟨n / 2, by omega, n % 2, by omega, by omega⟩
    rw [show cells lay4 bl s (m * 2 + e) j = digit 32 2 (Wit.y s ⟨m, hm⟩ j) e from
      cells4_resp bl s ⟨m, hm⟩ e he j]
    interval_cases e
    · rw [show digit 32 2 (Wit.y s ⟨m, hm⟩ j) 0 = lowDigit 32 (Wit.y s ⟨m, hm⟩ j) by
        simp [digit]]
      exact lowDigit32_abs _
    · rw [show digit 32 2 (Wit.y s ⟨m, hm⟩ j) 1 = top 32 (Wit.y s ⟨m, hm⟩ j) by simp [digit],
        top_eq (by norm_num), half_32]
      have h := hs ⟨m, hm⟩ j
      push_cast
      rw [abs_le]
      constructor <;> omega
  · by_cases h2 : n < 1780
    · obtain ⟨f, hf, d, hd, rfl⟩ : ∃ f < 12 + 96, ∃ d < 7, n = 512 * 2 + (f * 7 + d) :=
        ⟨(n - 1024) / 7, by omega, (n - 1024) % 7, by omega, by omega⟩
      rw [show cells lay4 bl s (512 * 2 + (f * 7 + d)) j =
          digit 32 7 (fieldRep 32 7 (Wit.fld s ⟨f, hf⟩ j)) d from
        cells4_field bl s ⟨f, hf⟩ d hd j]
      exact digit7_abs _ _
    · have := abs_le_one_of_sq (cells4_bin_sq bl s n (by omega) j)
      linarith

/-! ## One attempt of L4 -/

/-- Row `r < 7` of position `c.1`, shifted for coordinate `c.2`. -/
def ycell (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (r : Fin 7) (i : Fin 128) : ℤ :=
  shiftT (pack (cells lay4 bl s (r.val * 256 + c.1.val))) i c.2

/-- The last row of position `c.1`, shifted for coordinate `c.2`. -/
def xcell (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (i : Fin 128) : ℤ :=
  shiftT (pack (cells lay4 bl s (7 * 256 + c.1.val))) i c.2

theorem z4_eq (bl : BinLay) (s : St 4) (m : Fin 8 → Fin 128 → ℤ) (p : Fin 256) (k : Fin 128) :
    z4 bl s m p k =
      Zrow (ycell bl s (p, k)) (xcell bl s (p, k)) (fun r => m r.castSucc, m (Fin.last 7)) := by
  unfold z4 foldZ Zrow ycell xcell
  rw [Fin.sum_univ_castSucc]
  simp only [negMul_eq, dot, Fin.val_castSucc, Fin.val_last]

theorem ycell_dominated (bl : BinLay) (s : St 4) (hs : Legal4 s) (c : Fin 256 × Fin 128) :
    Dominated (ycell bl s c) :=
  cells_dominated c.2 (fun r => cells lay4 bl s (r.val * 256 + c.1.val))
    fun _ n => cells4_abs bl s hs _ n

theorem ycell_abs (bl : BinLay) (s : St 4) (hs : Legal4 s) (c : Fin 256 × Fin 128) (r : Fin 7)
    (i : Fin 128) : |ycell bl s c r i| ≤ 32 := by
  unfold ycell
  rw [abs_cell]
  exact pack_abs_le (fun a => cells4_abs bl s hs _ a) _

theorem xcell_abs (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (i : Fin 128) :
    |xcell bl s c i| ≤ 2 := by
  unfold xcell
  rw [abs_cell]
  exact pack_abs_le
    (fun a => abs_le_one_of_sq (cells4_bin_sq bl s _ (by have := c.1.isLt; omega) a)) _

theorem xcell_sq (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) :
    ∑ i, xcell bl s c i ^ 2 ≤ 224 := by
  unfold xcell
  rw [cell_sq_sum, pack_sq_sum, ← wLog_sum]
  refine sum_le_sum fun a _ => ?_
  have h := cells4_bin_sq bl s (7 * 256 + c.1.val) (by have := c.1.isLt; omega) a
  have := mul_le_mul_of_nonneg_left h (wLog_nonneg a.val)
  linarith

theorem rows_energy (N : ℕ → ℤ) (hN : ∀ m, 0 ≤ N m) :
    ∑ p : Fin 256, ∑ r : Fin 7, N (r.val * 256 + p.val) ≤ ∑ m ∈ range 2048, N m :=
  calc ∑ p : Fin 256, ∑ r : Fin 7, N (r.val * 256 + p.val)
      = ∑ r : Fin 7, ∑ p : Fin 256, N (r.val * 256 + p.val) := sum_comm
    _ = ∑ r ∈ range 7, ∑ d ∈ range 256, N (r * 256 + d) := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑ p : Fin 256, N (r * 256 + p.val)) 7]
        exact sum_congr rfl fun r _ => Fin.sum_univ_eq_sum_range (fun d => N (r * 256 + d)) 256
    _ ≤ ∑ r ∈ range 8, ∑ d ∈ range 256, N (r * 256 + d) := by
        rw [sum_range_succ _ 7]
        exact le_add_of_nonneg_right (sum_nonneg fun d _ => hN _)
    _ = ∑ m ∈ range 2048, N m := (sum_range_mul' N 256 8).symm

/-- The seven-row energies of all coordinates add up to at most `128 E(S_4)`. -/
theorem ycell_energy (bl : BinLay) (s : St 4) :
    ∑ c, ∑ r, ∑ i, ((ycell bl s c r i : ℤ) : ℝ) ^ 2 ≤ 128 * E4 bl s := by
  have h1 : ∀ (c : Fin 256 × Fin 128) (r : Fin 7), ∑ i, ((ycell bl s c r i : ℤ) : ℝ) ^ 2 =
      ((∑ j, pack (cells lay4 bl s (r.val * 256 + c.1.val)) j ^ 2 : ℤ) : ℝ) := fun c r => by
    rw [← cell_sq_sum c.2]
    unfold ycell
    push_cast
    rfl
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  unfold E4 energy
  have h3 := (Int.cast_le (R := ℝ)).2 (rows_energy
    (fun m => ∑ j, pack (cells lay4 bl s m) j ^ 2) fun m => sum_nonneg fun j _ => sq_nonneg _)
  push_cast at h3 ⊢
  linarith

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The encoding charge of one L4 attempt -/

theorem uPr_card {α : Type} [Fintype α] (A : α → Prop) :
    uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

/-- The probability on a product is the average over the second component. -/
theorem uPr_prod_avg {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (A : α × β → Prop) (f : β → ℝ) (hf : ∀ b, uPr α (fun a => A (a, b)) ≤ f b) :
    uPr (α × β) A * Fintype.card β ≤ ∑ b, f b := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hc : (#(univ.filter A) : ℝ) = ∑ b, (#(univ.filter fun a => A (a, b)) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_filter, ← univ_product_univ, sum_product_right]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  have h1 : ∀ b, (#(univ.filter fun a => A (a, b)) : ℝ) =
      uPr α (fun a => A (a, b)) * Fintype.card α := fun b => by
    rw [uPr_card]
    field_simp
  rw [uPr_card, hc, Fintype.card_prod]
  simp only [h1]
  rw [← sum_mul]
  push_cast
  have e : (∑ b, uPr α fun a => A (a, b)) * (Fintype.card α : ℝ) /
      ((Fintype.card α : ℝ) * Fintype.card β) * Fintype.card β = ∑ b, uPr α fun a => A (a, b) := by
    field_simp
  rw [e]
  exact sum_le_sum fun b _ => hf b

/-- **Hypothesis (pool law, upper form).** On the event that the pool gives `W` masks, all in the
inner level set, the masks are at most as likely as `W` independent uniform draws from `I`.
`Annulus.lean` proves this as `AkitaAnnulus.poolMasks_inner_le` with `card_innC_tuples`, for
`I` the masks of weight 31 in the inner level set, under its hypothesis `MaskBij`. -/
def PoolUpper (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) : Prop :=
  ∀ Q : (Fin W → Fin 128 → ℤ) → Prop,
    (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, Inner (m r)) ∧ Q m) ≤
      #((Fintype.piFinset fun _ : Fin W => I).filter Q)

/-- The masks as seven rows and the last row, the offsets by coordinate. -/
def splitAtt (x : Σ _ : Fin 256 → Fin 128 → Fin 64, Fin 8 → Fin 128 → ℤ) :
    ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (Fin 256 × Fin 128 → Fin 64) :=
  ((fun r => x.2 r.castSucc, x.2 (Fin.last 7)), fun c => x.1 c.1 c.2)

theorem splitAtt_injective : Function.Injective splitAtt := by
  rintro ⟨o, m⟩ ⟨o', m'⟩ h
  have h1 : (fun r : Fin 7 => m r.castSucc) = fun r => m' r.castSucc := congrArg (·.1.1) h
  have h2 : m (Fin.last 7) = m' (Fin.last 7) := congrArg (·.1.2) h
  have h3 : (fun c : Fin 256 × Fin 128 => o c.1 c.2) = fun c => o' c.1 c.2 := congrArg (·.2) h
  have hm : m = m' := funext fun r => by
    rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
    · exact congrFun h1 j
    · exact h2
  have ho : o = o' := funext fun p => funext fun k => congrFun h3 (p, k)
  rw [hm, ho]

/-- The tested value of an attempt with offsets `o` and masks `m` leaves the interval. -/
def OutR (bl : BinLay) (s : St 4) (o : Fin 256 → Fin 128 → Fin 64) (m : Fin 8 → Fin 128 → ℤ) :
    Prop :=
  ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((o p k).val - 32))

theorem not_inRange {P d : ℕ} {lo hi : ℤ} {y : Fin P → Fin d → ℤ} (h : ¬ InRange lo hi y) :
    ∃ p k, ¬ (lo ≤ y p k ∧ y p k ≤ hi) := by
  by_contra hc
  exact h fun p k => by
    by_contra hpk
    exact hc ⟨p, k, hpk⟩

theorem count_le (bl : BinLay) (s : St 4) (I : Finset (Fin 128 → ℤ)) :
    ∑ o : Fin 256 → Fin 128 → Fin 64,
        #((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) ≤
      #(badAll I (ycell bl s) (xcell bl s)) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn splitAtt (fun x => ?_) (splitAtt_injective.injOn)
  rw [mem_coe, mem_sigma, mem_filter, Fintype.mem_piFinset]
  rintro ⟨-, hm, hr⟩
  obtain ⟨p, k, hpk⟩ := not_inRange hr
  exact mem_badAll_of (fun r => hm _) (hm _) (p, k) (z4_eq bl s x.2 p k) hpk

theorem card_offsets : (Fintype.card (Fin 256 → Fin 128 → Fin 64) : ℝ) =
    (64 : ℝ) ^ Fintype.card (Fin 256 × Fin 128) := by
  rw [← Fintype.card_congr (Equiv.curry (Fin 256) (Fin 128) (Fin 64)), Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  rfl

theorem cancel_aux {u e N J : ℝ} (hN : 0 < N) (hJ : 0 < J) (h : u * N * J ≤ J * N * e) :
    u ≤ e := by
  have h5 : u * (N * J) ≤ e * (N * J) := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem charge_aux {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64))
        (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ OutR bl s a.2 m) ≤
      eps (E4 bl s) := by
  have hI0 : (0 : ℝ) < #I := by
    have hs0 : (0 : ℝ) < #(shell 128 31) := by
      rw [card_shell_128]
      unfold cardShell
      norm_num
    have h' : 12 * (#(shell 128 31) : ℝ) ≤ 25 * #I := by exact_mod_cast hI.mass
    linarith
  have hJ : (0 : ℝ) < (#I : ℝ) ^ 8 := pow_pos hI0 8
  have h1 := uPr_prod_avg
    (fun a : (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64) =>
      ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ OutR bl s a.2 m)
    (fun o => (#((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) : ℝ) /
      (#I : ℝ) ^ 8)
    (fun o => (le_div_iff₀ hJ).2 ((mul_comm _ _).trans_le (hP (OutR bl s o))))
  rw [← sum_div, le_div_iff₀ hJ] at h1
  have h2 := (Nat.cast_le (α := ℝ)).2 (count_le bl s I)
  rw [Nat.cast_sum] at h2
  have h3 := charge_total hI (ycell bl s) (xcell bl s) (fun c => ycell_dominated bl s hs c)
    (fun c => ycell_abs bl s hs c) (fun c => xcell_abs bl s c) (fun c => xcell_sq bl s c)
    (by simp) (ycell_energy bl s)
  have h4 := (h1.trans h2).trans h3
  rw [card_offsets] at h4
  exact cancel_aux (by positivity) hJ h4

/-- **Encoding charge** (`orbit.md`, "Encoding charge"; `completeness.md` Section 7.6). For a
legal `S_4`, every filter between the two level sets and every layout of the binary cells: in
one L4 attempt, the probability that the pool gives eight masks, all in the inner level set, and
the tested value `z_4 + o` leaves `[−2080, 2015]` in some coordinate is at most `ε(E(S_4))`. -/
theorem encoding_charge {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  charge_aux hI hP bl s hs

/-- The charge below an energy threshold `e4`, and the number of `budget.encoding_bound` at
`E*_4 = 24,558,997.5`. -/
theorem encoding_charge_le {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) {e4 : ℝ}
    (he : E4 bl s ≤ e4) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤ eps e4 :=
  (encoding_charge hI hP bl s hs).trans (eps_mono he)

theorem encoding_charge_star {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (he : E4 bl s ≤ 49117995 / 2) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      0.000157056 :=
  (encoding_charge_le hI hP bl s hs he).trans eps_star

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## Links to the other slices -/

/-- `Facts` from the form in which `Terminal.lean` and `Filter.lean` state isotropy: the cross
moments vanish and the diagonal second moment is `31/128`. -/
theorem facts_of_isotropic {I : Finset (Fin 128 → ℤ)} (hsub : I ⊆ shell 128 31)
    (hneg : ∀ c ∈ I, -c ∈ I) (hmass : 12 * #(shell 128 31) ≤ 25 * #I)
    (cross : ∀ i j, i ≠ j → ∑ c ∈ I, c i * c j = 0)
    (diag : ∀ i, 128 * ∑ c ∈ I, c i ^ 2 = #I * 31) : Facts I := by
  refine ⟨hsub, hneg, hmass, fun x => le_of_eq ?_⟩
  have hm : ∀ i j, ∑ c ∈ I, ((c i : ℤ) : ℝ) * (c j : ℝ) =
      if i = j then (#I : ℝ) * (31 / 128) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have h1 := congrArg (Int.cast : ℤ → ℝ) (diag i)
      push_cast at h1
      rw [itePos rfl]
      have e : ∑ c ∈ I, ((c i : ℤ) : ℝ) * (c i : ℝ) = ∑ c ∈ I, ((c i : ℤ) : ℝ) ^ 2 :=
        sum_congr rfl fun c _ => by ring
      rw [e]
      linarith
    · have h1 := congrArg (Int.cast : ℤ → ℝ) (cross i j h)
      push_cast at h1
      rw [iteNeg h]
      exact h1
  have e1 : ∀ c : Fin 128 → ℤ, (∑ i, x i * (c i : ℝ)) ^ 2 =
      ∑ i, ∑ j, x i * x j * ((c i : ℝ) * (c j : ℝ)) := fun c => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ i, ∑ c ∈ I, ∑ j, x i * x j * ((c i : ℝ) * (c j : ℝ)) =
      x i ^ 2 * ((#I : ℝ) * (31 / 128)) := fun i => by
    rw [sum_comm]
    simp only [← mul_sum, hm, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  simp only [e2]
  rw [← sum_mul]
  ring

theorem uPr_le_add3 {α : Type} [Fintype α] {A B C D : α → Prop}
    (h : ∀ a, A a → B a ∨ C a ∨ D a) : uPr α A ≤ uPr α B + uPr α C + uPr α D := by
  simp only [uPr_card]
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : univ.filter A ⊆ univ.filter B ∪ univ.filter C ∪ univ.filter D := fun a => by
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro ha
    rcases h a ha with hb | hc | hd
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr hd
  have h1 := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast h1

/-- **One L4 attempt, split as `completeness.md` Section 7 splits it**: an attempt that is not
admitted has no eight inner masks, or has them and breaks the cap, or has them and leaves the
range; the last event is charged `ε(E(S_4))`. -/
theorem not_adm4_le {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ¬ adm4 F bl s a) ≤
      uPr (At 4) (fun a => ¬ ∃ m, poolMasks F 8 a.1 = some m ∧ ∀ r, Inner (m r)) +
        uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
          ¬ normSq (z4 bl s m) ≤ 776026197) + eps (E4 bl s) := by
  refine (uPr_le_add3 fun a ha => ?_).trans (add_le_add (le_refl _) (encoding_charge hI hP bl s hs))
  by_cases hG : ∃ m, poolMasks F 8 a.1 = some m ∧ ∀ r, Inner (m r)
  · obtain ⟨m, hm, hin⟩ := hG
    by_cases hc : normSq (z4 bl s m) ≤ 776026197
    · exact Or.inr (Or.inr ⟨m, hm, hin, fun hr => ha ⟨m, hm, hc, hr⟩⟩)
    · exact Or.inr (Or.inl ⟨m, hm, hin, hc⟩)
  · exact Or.inl hG

end C1

end AkitaOffset

#print axioms AkitaOffset.Enc.sum_vertex
#print axioms AkitaOffset.Enc.coord_first
#print axioms AkitaOffset.Enc.coord_second
#print axioms AkitaOffset.Enc.chord_min
#print axioms AkitaOffset.Enc.eps_mono
#print axioms AkitaOffset.Enc.eps_star
#print axioms AkitaOffset.Enc.eps_le_cap
#print axioms AkitaOffset.Enc.charge_total
#print axioms AkitaOffset.C1.cells_dominated
#print axioms AkitaOffset.C1.encoding_charge
#print axioms AkitaOffset.C1.encoding_charge_le
#print axioms AkitaOffset.C1.encoding_charge_star
#print axioms AkitaOffset.C1.facts_of_isotropic
#print axioms AkitaOffset.C1.not_adm4_le

