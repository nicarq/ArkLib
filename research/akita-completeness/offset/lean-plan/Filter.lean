import Mathlib

/-! The operator-norm challenge filter of Akita (ePrint 2026/1983, Appendix H) at the fold
levels L4, L5 and T: signed 31-subsets of 128 positions kept when the maximum modulus on the odd
256th roots of unity is at most 13.

Sources: archive `admissionlaw/orbit.md` (sampling law), `proof.md` (isotropy, sandwich),
`annulus.md` (annulus mass), `certificate.py`, `schedule/referee/pool.py`.

Contents.
* Section 1: the signed coordinate permutations `c(X) ↦ X^v c(X^u) mod X^d + 1`, `u` odd.
* Section 2: every finite family invariant under them has second moment `(w/d)·Id` and mean zero
  (`sum_mul_eq_zero`, `card_mul_sum_sq`, `sum_sq_linear`, `sum_coord_eq_zero`), for `d = 2^e`.
* Section 3: the level sets `{ρ < t}` and `{ρ ≤ t}` of the shell are invariant
  (`level_invariant`), hence isotropic (`inner_second_moment`).
* Section 4: the filter sandwich as a hypothesis on the code (`Sandwich`) and isotropy of the
  inner set at `d = 128` (`innerSet_second_moment`).
* Section 5: the shell count and the pool run-out bounds (`card_poolFail_le`, `failNum_L4`).
* Sections 6 and 7: the acceptance rate `|I| ≥ (12/25)·|shell|` (`alpha`) from a dual polynomial
  whose positivity and whose moments the kernel checks. The data is produced by
  `filter/gen_alpha.py` from the archive certificate `refs/cert_d128_w31_gamma13.json`.
* Section 8: the annulus reduced to one frequency (`card_annulus_le`), the open premise
  `AnnulusOne`, and the consequences `inner_ratio`, `accFloor_le`, `pool_runout_L4`. -/

open Finset

namespace AkitaFilter

/-! ## 1. Signed coordinate permutations -/

section Action

variable {d : ℕ} [NeZero d]

/-- The coefficient of `X^m` of `c` read modulo `X^d + 1`: `X^(m + d) = -X^m`. -/
def nega (c : Fin d → ℤ) (m : ℕ) : ℤ :=
  (-1) ^ (m / d) * c ⟨m % d, Nat.mod_lt _ (NeZero.pos d)⟩

/-- The map `c(X) ↦ X^v' c(X^u') mod X^d + 1`, written through its inverse substitution: entry
`i` of the image is the coefficient of `X^(u i + v)` of `c`. As `(u, v)` ranges over odd `u` and
all `v`, these are all the maps `c(X) ↦ X^v' c(X^u')` with `u'` odd (`proof.md`, "Why the outer
family is exactly isotropic"). -/
def act (u v : ℕ) (c : Fin d → ℤ) : Fin d → ℤ := fun i => nega c (u * i + v)

/-- The position that `act u v` reads at entry `i`. -/
def perm (u v : ℕ) (i : Fin d) : Fin d := ⟨(u * i + v) % d, Nat.mod_lt _ (NeZero.pos d)⟩

theorem act_apply (u v : ℕ) (c : Fin d → ℤ) (i : Fin d) :
    act u v c i = (-1) ^ ((u * i + v) / d) * c (perm u v i) := rfl

theorem nega_add_mul (c : Fin d → ℤ) (m n : ℕ) : nega c (m + n * d) = (-1) ^ n * nega c m := by
  have hd : 0 < d := NeZero.pos d
  unfold nega
  have h1 : (m + n * d) / d = m / d + n := Nat.add_mul_div_right m n hd
  have h2 : (m + n * d) % d = m % d := Nat.add_mul_mod_self_right m n d
  simp only [h1, h2, pow_add]
  ring

theorem nega_of_lt (c : Fin d → ℤ) (i : Fin d) : nega c i = c i := by
  unfold nega
  have h1 : (i : ℕ) / d = 0 := Nat.div_eq_of_lt i.2
  have h2 : (⟨(i : ℕ) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.2)
  rw [h1, h2]
  simp

theorem perm_bijective (u v : ℕ) (hu : Nat.Coprime u d) :
    Function.Bijective (perm (d := d) u v) := by
  refine Finite.injective_iff_bijective.1 fun i j h => ?_
  have h' : (u * i + v) % d = (u * j + v) % d := congrArg Fin.val h
  have h1 : u * i ≡ u * j [MOD d] := Nat.ModEq.add_right_cancel' v h'
  have h2 : (i : ℕ) ≡ j [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.1 hu) h1
  refine Fin.ext ?_
  rw [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
  exact h2

theorem act_injective (u v : ℕ) (hu : Nat.Coprime u d) :
    Function.Injective (act (d := d) u v) := by
  intro c c' h
  funext j
  obtain ⟨i, rfl⟩ := (perm_bijective u v hu).2 j
  have hi := congrFun h i
  rw [act_apply, act_apply] at hi
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hi

/-- A sum of an even function of the entries is unchanged. -/
theorem sum_comp_act {M : Type*} [AddCommMonoid M] (φ : ℤ → M) (hφ : ∀ x, φ (-x) = φ x)
    (u v : ℕ) (hu : Nat.Coprime u d) (c : Fin d → ℤ) :
    ∑ i, φ (act u v c i) = ∑ i, φ (c i) := by
  have h (i : Fin d) : φ (act u v c i) = φ (c (perm u v i)) := by
    rw [act_apply]
    rcases neg_one_pow_eq_or ℤ ((u * i + v) / d) with h | h <;> simp [h, hφ]
  simp_rw [h]
  exact (perm_bijective u v hu).sum_comp fun j => φ (c j)

/-- The value of `c` at `ω`. -/
noncomputable def eval (c : Fin d → ℤ) (ω : ℂ) : ℂ := ∑ i : Fin d, (c i : ℂ) * ω ^ (i : ℕ)

theorem nega_mul_pow (c : Fin d → ℤ) {ω : ℂ} (hω : ω ^ d = -1) (m : ℕ) :
    (nega c m : ℂ) * ω ^ m =
      (c ⟨m % d, Nat.mod_lt _ (NeZero.pos d)⟩ : ℂ) * ω ^ (m % d) := by
  have hm : ω ^ m = (-1) ^ (m / d) * ω ^ (m % d) := by
    conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hω]
  have hs : ((-1 : ℂ) ^ (m / d)) * (-1) ^ (m / d) = 1 := by
    rw [← mul_pow]
    norm_num
  unfold nega
  rw [hm]
  push_cast
  linear_combination (c ⟨m % d, Nat.mod_lt _ (NeZero.pos d)⟩ : ℂ) * ω ^ (m % d) * hs

/-- Odd substitution permutes the roots of `X^d + 1`, and the monomial factor is a root of
unity: `ω'^v · (act u v c)(ω) = c(ω')` with `ω = ω'^u`. -/
theorem eval_act (u v : ℕ) (hu : Nat.Coprime u (2 * d)) (c : Fin d → ℤ) {ω : ℂ}
    (hω : ω ^ d = -1) :
    ∃ ω' : ℂ, ω' ^ d = -1 ∧ ω' ^ v * eval (act u v c) ω = eval c ω' := by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨u', -, hu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu (by omega)
  have key : u * u' = 2 * d * (u * u' / (2 * d)) + 1 := by
    conv_lhs => rw [← Nat.div_add_mod (u * u') (2 * d), hu']
  have hodd : Odd u' := by
    have : Odd (u * u') := by
      rw [key]
      exact ⟨d * (u * u' / (2 * d)), by ring⟩
    exact (Nat.odd_mul.1 this).2
  have h2d : ω ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hω]
    norm_num
  refine ⟨ω ^ u', ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hω, hodd.neg_one_pow]
  · have hback : (ω ^ u') ^ u = ω := by
      rw [← pow_mul, mul_comm, key, pow_add, pow_mul, h2d]
      simp
    have hω' : (ω ^ u') ^ d = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω, hodd.neg_one_pow]
    unfold eval
    rw [mul_sum]
    have hterm (i : Fin d) : (ω ^ u') ^ v * ((act u v c i : ℂ) * ω ^ (i : ℕ)) =
        (c (perm u v i) : ℂ) * (ω ^ u') ^ ((perm u v i : Fin d) : ℕ) := by
      have h := nega_mul_pow c hω' (u * i + v)
      have hpow : (ω ^ u') ^ (u * i + v) = ω ^ (i : ℕ) * (ω ^ u') ^ v := by
        rw [pow_add, pow_mul, hback]
      rw [hpow] at h
      refine Eq.trans ?_ h
      unfold act
      ring
    simp_rw [hterm]
    exact (perm_bijective u v hu.coprime_mul_left_right).sum_comp
      fun j => (c j : ℂ) * (ω ^ u') ^ (j : ℕ)

theorem norm_eq_one_of_pow_eq_neg_one {ω : ℂ} (hω : ω ^ d = -1) : ‖ω‖ = 1 := by
  have h : ‖ω‖ ^ d = 1 := by rw [← norm_pow, hω]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d)).1 h

/-- The spectrum of the image is a rearrangement of the spectrum of `c`. -/
theorem norm_eval_act (u v : ℕ) (hu : Nat.Coprime u (2 * d)) (c : Fin d → ℤ) {ω : ℂ}
    (hω : ω ^ d = -1) : ∃ ω' : ℂ, ω' ^ d = -1 ∧ ‖eval (act u v c) ω‖ = ‖eval c ω'‖ := by
  obtain ⟨ω', hω', h⟩ := eval_act u v hu c hω
  refine ⟨ω', hω', ?_⟩
  rw [← h, norm_mul, norm_pow, norm_eq_one_of_pow_eq_neg_one hω', one_pow, one_mul]

end Action

/-! ## 2. Isotropy of invariant families -/

section Isotropy

variable {d : ℕ} [NeZero d]

/-- A finite family of vectors closed under every map `c(X) ↦ X^v c(X^u)`, `u` odd. -/
def Invariant (S : Finset (Fin d → ℤ)) : Prop :=
  ∀ u v : ℕ, Nat.Coprime u (2 * d) → ∀ c ∈ S, act u v c ∈ S

theorem Invariant.image_eq {S : Finset (Fin d → ℤ)} (hS : Invariant S) (u v : ℕ)
    (hu : Nat.Coprime u (2 * d)) : S.image (act u v) = S := by
  refine eq_of_subset_of_card_le (fun c hc => ?_) ?_
  · obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
    exact hS u v hu c' hc'
  · rw [card_image_of_injective _ (act_injective u v hu.coprime_mul_left_right)]

/-- Summation over an invariant family is unchanged by the action. -/
theorem Invariant.sum_comp {S : Finset (Fin d → ℤ)} (hS : Invariant S) {M : Type*}
    [AddCommMonoid M] (u v : ℕ) (hu : Nat.Coprime u (2 * d)) (F : (Fin d → ℤ) → M) :
    ∑ c ∈ S, F (act u v c) = ∑ c ∈ S, F c := by
  conv_rhs => rw [← hS.image_eq u v hu]
  rw [sum_image fun a _ b _ h => act_injective u v hu.coprime_mul_left_right h]

/-- Mean zero: `c ↦ -c` is the map `X^d`. -/
theorem sum_coord_eq_zero {S : Finset (Fin d → ℤ)} (hS : Invariant S) (i : Fin d) :
    ∑ c ∈ S, c i = 0 := by
  have h := hS.sum_comp 1 d (Nat.coprime_one_left _) fun c => c i
  have hneg (c : Fin d → ℤ) : act 1 d c i = -c i := by
    unfold act
    have := nega_add_mul c i 1
    rw [nega_of_lt] at this
    simpa using this
  simp_rw [hneg, sum_neg_distrib] at h
  omega

/-- Monomial shifts equate the diagonal second moments. -/
theorem sum_sq_eq {S : Finset (Fin d → ℤ)} (hS : Invariant S) (i j : Fin d) :
    ∑ c ∈ S, c i ^ 2 = ∑ c ∈ S, c j ^ 2 := by
  have h := hS.sum_comp 1 (j + (d - i)) (Nat.coprime_one_left _) fun c => c i ^ 2
  have hsh (c : Fin d → ℤ) : act 1 (j + (d - i)) c i = -c j := by
    unfold act
    have h1 : 1 * (i : ℕ) + ((j : ℕ) + (d - i)) = j + 1 * d := by
      have := i.2
      omega
    have := nega_add_mul c j 1
    rw [nega_of_lt] at this
    rw [h1]
    simpa using this
  simp_rw [hsh, neg_sq] at h
  exact h.symm

/-- The trace: `d` times a diagonal second moment is the total energy. -/
theorem card_mul_sum_sq {S : Finset (Fin d → ℤ)} (hS : Invariant S) {w : ℤ}
    (hw : ∀ c ∈ S, ∑ i, c i ^ 2 = w) (i : Fin d) :
    (d : ℤ) * ∑ c ∈ S, c i ^ 2 = #S * w := by
  have h1 : ∑ j : Fin d, ∑ c ∈ S, c j ^ 2 = (d : ℤ) * ∑ c ∈ S, c i ^ 2 := by
    rw [sum_congr rfl fun j _ => sum_sq_eq hS j i]
    simp
  rw [← h1, sum_comm, sum_congr rfl hw]
  simp

end Isotropy

section PowerOfTwo

variable {d : ℕ} [NeZero d] {e : ℕ}

/-- For `i ≠ j` the map with `u = 1 + d/g`, `g = gcd(d, j - i)`, fixes entry `i` and negates
entry `j` (`proof.md`). This needs `d` to be a power of two. -/
theorem sum_mul_eq_zero (hd : d = 2 ^ e) {S : Finset (Fin d → ℤ)} (hS : Invariant S)
    {i j : Fin d} (hij : i ≠ j) : ∑ c ∈ S, c i * c j = 0 := by
  subst hd
  wlog hlt : (i : ℕ) < j generalizing i j
  · have hji : (j : ℕ) < i := by
      rcases Nat.lt_trichotomy (i : ℕ) j with h | h | h
      · exact absurd h hlt
      · exact absurd (Fin.ext h) hij
      · exact h
    rw [sum_congr rfl fun c _ => mul_comm (c i) (c j)]
    exact this hij.symm hji
  obtain ⟨a, o, ho, hao⟩ := Nat.exists_eq_two_pow_mul_odd (n := (j : ℕ) - i) (by omega)
  have ha : a < e := by
    by_contra hcon
    have h1 : 2 ^ e ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ a ≤ (j : ℕ) - i := by
      rw [hao]
      exact Nat.le_mul_of_pos_right _ ho.pos
    have := j.2
    omega
  set p := 2 ^ (e - a) with hp
  have hpD : p * 2 ^ a = 2 ^ e := by
    rw [hp, ← pow_add]
    congr 1
    omega
  have hple : p ≤ 2 ^ e := by
    rw [← hpD]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hcop : Nat.Coprime (1 + p) (2 * 2 ^ e) := by
    have hodd : Odd (1 + p) := by
      rw [hp]
      have : Even (2 ^ (e - a)) := (Nat.even_pow' (by omega)).2 even_two
      exact this.one_add
    have h2 : Nat.Coprime (1 + p) 2 := Nat.coprime_two_right.2 hodd
    rw [← pow_succ']
    exact Nat.Coprime.pow_right _ h2
  set v := (2 * 2 ^ e - p) * (i : ℕ) with hv
  have hsum : 2 * 2 ^ e - p + p = 2 * 2 ^ e := by omega
  have hi (c : Fin (2 ^ e) → ℤ) : act (1 + p) v c i = c i := by
    unfold act
    have h1 : (1 + p) * (i : ℕ) + v = i + (2 * i) * 2 ^ e := by
      rw [hv]
      calc (1 + p) * (i : ℕ) + (2 * 2 ^ e - p) * i = i + (2 * 2 ^ e - p + p) * i := by ring
        _ = i + (2 * i) * 2 ^ e := by rw [hsum]; ring
    rw [h1, nega_add_mul, nega_of_lt]
    simp
  have hj (c : Fin (2 ^ e) → ℤ) : act (1 + p) v c j = -c j := by
    unfold act
    have hjt : (j : ℕ) = i + (2 ^ a * o) := by omega
    have h1 : (1 + p) * (j : ℕ) + v = j + (o + 2 * i) * 2 ^ e := by
      rw [hv]
      calc (1 + p) * (j : ℕ) + (2 * 2 ^ e - p) * i
          = (1 + p) * (i + 2 ^ a * o) + (2 * 2 ^ e - p) * i := by rw [hjt]
        _ = i + 2 ^ a * o + (p * 2 ^ a) * o + (2 * 2 ^ e - p + p) * i := by ring
        _ = i + 2 ^ a * o + 2 ^ e * o + (2 * 2 ^ e) * i := by rw [hpD, hsum]
        _ = (i + 2 ^ a * o) + (o + 2 * i) * 2 ^ e := by ring
        _ = j + (o + 2 * i) * 2 ^ e := by rw [← hjt]
    have hodd : Odd (o + 2 * (i : ℕ)) := ho.add_even (even_two_mul _)
    rw [h1, nega_add_mul, nega_of_lt, hodd.neg_one_pow]
    simp
  have h := hS.sum_comp (1 + p) v hcop fun c => c i * c j
  simp_rw [hi, hj, mul_neg, sum_neg_distrib] at h
  omega

/-- **Isotropy.** The second-moment matrix of an invariant family of constant energy `w` in
dimension `d = 2^e` is `(w/d)·Id`: for every direction `x`, the sum of `⟨c, x⟩²` over the family
is `#S · (w/d) · ‖x‖²`. -/
theorem sum_sq_linear (hd : d = 2 ^ e) {S : Finset (Fin d → ℤ)} (hS : Invariant S) {w : ℤ}
    (hw : ∀ c ∈ S, ∑ i, c i ^ 2 = w) (x : Fin d → ℝ) :
    ∑ c ∈ S, (∑ i, x i * (c i : ℝ)) ^ 2 = #S * ((w : ℝ) / d) * ∑ i, x i ^ 2 := by
  have hexp (c : Fin d → ℤ) : (∑ i, x i * (c i : ℝ)) ^ 2 =
      ∑ i, ∑ j, (x i * x j) * ((c i * c j : ℤ) : ℝ) := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [hexp]
  rw [sum_comm]
  have hrow (i : Fin d) : ∑ c ∈ S, ∑ j, (x i * x j) * ((c i * c j : ℤ) : ℝ) =
      x i ^ 2 * (#S * ((w : ℝ) / d)) := by
    rw [sum_comm]
    simp_rw [← mul_sum, ← Int.cast_sum]
    rw [sum_eq_single i]
    · have h := card_mul_sum_sq hS hw i
      have hsq : ∑ c ∈ S, c i * c i = ∑ c ∈ S, c i ^ 2 :=
        sum_congr rfl fun c _ => (sq (c i)).symm
      rw [hsq]
      have h' : (d : ℝ) * ((∑ c ∈ S, c i ^ 2 : ℤ) : ℝ) = #S * (w : ℝ) := by
        exact_mod_cast h
      generalize ((∑ c ∈ S, c i ^ 2 : ℤ) : ℝ) = T at h' ⊢
      have hne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      field_simp
      linear_combination x i ^ 2 * h'
    · intro j _ hji
      rw [sum_mul_eq_zero hd hS (Ne.symm hji)]
      simp
    · simp
  rw [sum_congr rfl fun i _ => hrow i, ← sum_mul]
  ring

end PowerOfTwo

/-! ## 3. The shell and its spectral level sets -/

section Shell

variable {d : ℕ} [NeZero d]

/-- A signed `w`-subset of the `d` positions: entries in `{0, 1, -1}`, exactly `w` nonzero. -/
def IsShell (w : ℕ) (c : Fin d → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #{i | c i ≠ 0} = w

instance (w : ℕ) : DecidablePred (IsShell (d := d) w) := fun c => by
  unfold IsShell
  infer_instance

/-- The full shell of signed `w`-subsets. -/
def shell (d w : ℕ) [NeZero d] : Finset (Fin d → ℤ) :=
  {c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ) | IsShell w c}

theorem mem_shell {w : ℕ} {c : Fin d → ℤ} : c ∈ shell d w ↔ IsShell w c := by
  unfold shell
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  simpa using h.1 i

theorem IsShell.act {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) (u v : ℕ)
    (hu : Nat.Coprime u d) : IsShell w (act u v c) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [act_apply]
    rcases neg_one_pow_eq_or ℤ ((u * i + v) / d) with h | h <;>
      rcases hc.1 (perm u v i) with h' | h' | h' <;> simp [h, h']
  · have h := sum_comp_act (fun x : ℤ => if x ≠ 0 then 1 else 0) (by simp) u v hu c
    rw [← hc.2, card_filter, card_filter]
    exact h

omit [NeZero d] in
theorem IsShell.energy {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) : ∑ i, c i ^ 2 = (w : ℤ) := by
  rw [← hc.2, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rcases hc.1 i with h | h | h <;> simp [h]

/-- The odd `2d`-th root of unity `exp(iπ(2k+1)/d)`. -/
noncomputable def oddRoot (d : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (2 * k + 1) / d)

theorem oddRoot_pow (k : ℕ) : oddRoot d k ^ d = -1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold oddRoot
  rw [← Complex.exp_nat_mul]
  have h : (d : ℂ) * (Real.pi * Complex.I * (2 * k + 1) / d) =
      Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]
  simp

/-- The roots of `X^d + 1` are exactly the `d` odd `2d`-th roots of unity. -/
theorem exists_oddRoot {ω : ℂ} (hω : ω ^ d = -1) : ∃ k < d, oddRoot d k = ω := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h0 : oddRoot d 0 ≠ 0 := Complex.exp_ne_zero _
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne d)] at hω
    norm_num at hω
  have hq : (Units.mk0 (ω / oddRoot d 0) (div_ne_zero hω0 h0)) ∈ rootsOfUnity d ℂ := by
    rw [_root_.mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_mk0, div_pow, hω, oddRoot_pow]
    norm_num
  obtain ⟨k, hk, h⟩ := (Complex.mem_rootsOfUnity d _).1 hq
  refine ⟨k, hk, ?_⟩
  rw [Units.val_mk0] at h
  have hω' : ω = Complex.exp (2 * Real.pi * Complex.I * (k / d)) * oddRoot d 0 := by
    rw [h, div_mul_cancel₀ _ h0]
  rw [hω']
  unfold oddRoot
  rw [← Complex.exp_add]
  congr 1
  field_simp
  push_cast
  ring

/-- A condition on every modulus `|c(ω)|`, `ω` a root of `X^d + 1`. -/
def Spectral (p : ℝ → Prop) (c : Fin d → ℤ) : Prop := ∀ ω : ℂ, ω ^ d = -1 → p ‖eval c ω‖

theorem spectral_iff (p : ℝ → Prop) (c : Fin d → ℤ) :
    Spectral p c ↔ ∀ k : Fin d, p ‖eval c (oddRoot d k)‖ := by
  refine ⟨fun h k => h _ (oddRoot_pow k), fun h ω hω => ?_⟩
  obtain ⟨k, hk, rfl⟩ := exists_oddRoot hω
  exact h ⟨k, hk⟩

theorem Spectral.act {p : ℝ → Prop} {c : Fin d → ℤ} (hc : Spectral p c) (u v : ℕ)
    (hu : Nat.Coprime u (2 * d)) : Spectral p (act u v c) := by
  intro ω hω
  obtain ⟨ω', hω', h⟩ := norm_eval_act u v hu c hω
  rw [h]
  exact hc ω' hω'

/-- The operator norm `ρ(c) = max_k |c(exp(iπ(2k+1)/d))|` of Appendix H. -/
noncomputable def rho (c : Fin d → ℤ) : ℝ :=
  univ.sup' (univ_nonempty_iff.2 ⟨⟨0, NeZero.pos d⟩⟩) fun k : Fin d => ‖eval c (oddRoot d k)‖

theorem rho_lt_iff (c : Fin d → ℤ) (t : ℝ) : rho c < t ↔ Spectral (· < t) c := by
  unfold rho
  rw [sup'_lt_iff, spectral_iff]
  simp

theorem rho_le_iff (c : Fin d → ℤ) (t : ℝ) : rho c ≤ t ↔ Spectral (· ≤ t) c := by
  unfold rho
  rw [sup'_le_iff, spectral_iff]
  simp

/-- The shell elements whose whole spectrum satisfies `p`. -/
noncomputable def level (d w : ℕ) [NeZero d] (p : ℝ → Prop) : Finset (Fin d → ℤ) :=
  @Finset.filter _ (Spectral p) (Classical.decPred _) (shell d w)

theorem mem_level {w : ℕ} {p : ℝ → Prop} {c : Fin d → ℤ} :
    c ∈ level d w p ↔ IsShell w c ∧ Spectral p c := by
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_congr_left fun _ => mem_shell)

/-- **Invariance of the filter.** Every spectral level set of the shell is closed under the
signed coordinate permutations, with a strict or a weak threshold, and with no assumption on the
rounded filter. -/
theorem level_invariant (w : ℕ) (p : ℝ → Prop) : Invariant (level d w p) := by
  intro u v hu c hc
  rw [mem_level] at hc ⊢
  exact ⟨hc.1.act u v hu.coprime_mul_left_right, hc.2.act u v hu⟩

theorem level_energy {w : ℕ} {p : ℝ → Prop} (c : Fin d → ℤ) (hc : c ∈ level d w p) :
    ∑ i, c i ^ 2 = (w : ℤ) := (mem_level.1 hc).1.energy

/-- The inner set `{c : ρ(c) < t}` of the shell. -/
noncomputable def inner (d w : ℕ) [NeZero d] (t : ℝ) : Finset (Fin d → ℤ) := level d w (· < t)

/-- The outer set `{c : ρ(c) ≤ t}` of the shell. -/
noncomputable def outer (d w : ℕ) [NeZero d] (t : ℝ) : Finset (Fin d → ℤ) := level d w (· ≤ t)

theorem mem_inner {w : ℕ} {t : ℝ} {c : Fin d → ℤ} : c ∈ inner d w t ↔ IsShell w c ∧ rho c < t := by
  rw [inner, mem_level, rho_lt_iff]

theorem mem_outer {w : ℕ} {t : ℝ} {c : Fin d → ℤ} : c ∈ outer d w t ↔ IsShell w c ∧ rho c ≤ t := by
  rw [outer, mem_level, rho_le_iff]

theorem inner_subset_outer {w : ℕ} {s t : ℝ} (h : s ≤ t) : inner d w s ⊆ outer d w t := by
  intro c hc
  rw [mem_inner] at hc
  rw [mem_outer]
  exact ⟨hc.1, (hc.2.trans_le h).le⟩

/-- Isotropy of an inner set in dimension `d = 2^e`: second-moment matrix `(w/d)·Id`. -/
theorem inner_second_moment {e : ℕ} (hd : d = 2 ^ e) (w : ℕ) (t : ℝ) (x : Fin d → ℝ) :
    ∑ c ∈ inner d w t, (∑ i, x i * (c i : ℝ)) ^ 2 =
      #(inner d w t) * ((w : ℝ) / d) * ∑ i, x i ^ 2 := by
  have h := sum_sq_linear hd (level_invariant w (· < t)) (w := w) (fun c hc => level_energy c hc) x
  rw [Int.cast_natCast] at h
  exact h

theorem inner_mean (w : ℕ) (t : ℝ) (i : Fin d) : ∑ c ∈ inner d w t, c i = 0 :=
  sum_coord_eq_zero (level_invariant w (· < t)) i

theorem inner_cross {e : ℕ} (hd : d = 2 ^ e) (w : ℕ) (t : ℝ) {i j : Fin d} (hij : i ≠ j) :
    ∑ c ∈ inner d w t, c i * c j = 0 :=
  sum_mul_eq_zero hd (level_invariant w (· < t)) hij

theorem inner_diag (w : ℕ) (t : ℝ) (i : Fin d) :
    (d : ℤ) * ∑ c ∈ inner d w t, c i ^ 2 = #(inner d w t) * w :=
  card_mul_sum_sq (level_invariant w (· < t)) (fun c hc => level_energy c hc) i

end Shell

/-! ## 4. The filter at L4, L5 and T: `d = 128`, weight 31, threshold 13 -/

section Akita

variable {d : ℕ} [NeZero d]

/-- The inner threshold `13 - 351·2^-48` of `orbit.md`. -/
noncomputable def innerRadius : ℝ := 13 - 351 / 2 ^ 48

/-- The inner set `I` of `orbit.md`: the signed 31-subsets with `ρ < 13 - 351·2^-48`. The
statements below take `d` with a hypothesis `d = 128`, so that they apply to whichever instance
of `NeZero 128` a caller has: unifying two instance terms at the literal 128 exceeds the
elaborator's recursion limit. -/
noncomputable def innerSet (d : ℕ) [NeZero d] : Finset (Fin d → ℤ) := inner d 31 innerRadius

/-- The outer set `O`: the signed 31-subsets with `ρ ≤ 13`. -/
noncomputable def outerSet (d : ℕ) [NeZero d] : Finset (Fin d → ℤ) := outer d 31 13

/-- **Trust boundary.** The hypothesis on the code: the set `A` of signed vectors that the
integer operator-norm predicate accepts lies between the two level sets,
`{ρ < 13 - 351·2^-48} ⊆ A ⊆ {ρ ≤ 13}` (`proof.md`, "Why the paper's inputs satisfy the
assumptions"). Lean does not see the code; this is premise 26 of `PLAN.md`. -/
structure Sandwich (A : Finset (Fin d → ℤ)) : Prop where
  inner_subset : innerSet d ⊆ A
  subset_outer : A ⊆ outerSet d

theorem innerSet_subset_outerSet : innerSet d ⊆ outerSet d :=
  inner_subset_outer (by unfold innerRadius; norm_num)

/-- **Isotropy on `I`** (`orbit.md` line 16): the law uniform on `I` has second-moment matrix
exactly `(31/128)·Id`. -/
theorem innerSet_second_moment (hd : d = 128) (x : Fin d → ℝ) :
    ∑ c ∈ innerSet d, (∑ i, x i * (c i : ℝ)) ^ 2 = #(innerSet d) * (31 / 128) * ∑ i, x i ^ 2 := by
  have h := inner_second_moment (d := d) (e := 7) (by rw [hd]; norm_num) 31 innerRadius x
  rw [show ((31 : ℕ) : ℝ) = 31 by norm_num, show (d : ℝ) = 128 by rw [hd]; norm_num] at h
  exact h

/-- The law uniform on `I` has mean zero. -/
theorem innerSet_mean (i : Fin d) : ∑ c ∈ innerSet d, c i = 0 :=
  inner_mean 31 innerRadius i

/-- Entry form of the isotropy: distinct coordinates are uncorrelated on `I`. -/
theorem innerSet_cross (hd : d = 128) {i j : Fin d} (hij : i ≠ j) :
    ∑ c ∈ innerSet d, c i * c j = 0 :=
  inner_cross (e := 7) (by rw [hd]; norm_num) 31 innerRadius hij

/-- Entry form of the isotropy: `128 · Σ_I c_i² = 31 · #I`. -/
theorem innerSet_diag (hd : d = 128) (i : Fin d) :
    128 * ∑ c ∈ innerSet d, c i ^ 2 = #(innerSet d) * 31 := by
  have h := inner_diag 31 innerRadius i
  rw [show (d : ℤ) = 128 by rw [hd]; norm_num] at h
  unfold innerSet
  exact_mod_cast h

end Akita

/-! ## 5. Counting: the size of the shell and the pool run-out -/

section Counting

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

omit [DecidableEq α] in
theorem card_piFinset_ite (P Q : Finset α) (T : Finset ι) :
    #(Fintype.piFinset fun i => if i ∈ T then P else Q) =
      #P ^ #T * #Q ^ (Fintype.card ι - #T) := by
  rw [Fintype.card_piFinset]
  have h (i : ι) : #(if i ∈ T then P else Q) = if i ∈ T then #P else #Q := by split <;> rfl
  simp_rw [h]
  rw [prod_ite, prod_const, prod_const]
  have h1 : ({i | i ∈ T} : Finset ι) = T := by ext i; simp
  have h2 : #({i | i ∉ T} : Finset ι) = Fintype.card ι - #T := by
    rw [← card_compl]
    congr 1
    ext i
    simp
  rw [h1, h2]

/-- The functions into `P ∪ Q` whose `P`-positions are exactly `T`. -/
theorem filter_count_fiber (P Q : Finset α) (hPQ : Disjoint P Q) {j : ℕ} {T : Finset ι}
    (hT : T ∈ powersetCard j (univ : Finset ι)) :
    {f ∈ ({f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}) |
      ({i | f i ∈ P} : Finset ι) = T} = Fintype.piFinset fun i => if i ∈ T then P else Q := by
  have hTc : #T = j := (mem_powersetCard.1 hT).2
  subst hTc
  ext f
  simp only [mem_filter, Fintype.mem_piFinset, mem_union]
  constructor
  · rintro ⟨⟨hf, -⟩, hT'⟩ i
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      rw [← hT'] at hi
      exact (mem_filter.1 hi).2
    · simp only [hi, ↓reduceIte]
      rcases hf i with h | h
      · exact absurd (hT' ▸ mem_filter.2 ⟨mem_univ i, h⟩) hi
      · exact h
  · intro h
    have hT' : ({i | f i ∈ P} : Finset ι) = T := by
      ext i
      rw [mem_filter]
      have hi' := h i
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte] at hi'
        simp [hi', hi]
      · simp only [hi, ↓reduceIte] at hi'
        simp only [mem_univ, true_and, hi, iff_false]
        exact fun hP => disjoint_left.1 hPQ hP hi'
    refine ⟨⟨fun i => ?_, by rw [hT']⟩, hT'⟩
    have hi' := h i
    split at hi'
    · exact Or.inl hi'
    · exact Or.inr hi'

theorem filter_count_maps (P Q : Finset α) (j : ℕ) :
    ∀ f ∈ ({f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}),
      ({i | f i ∈ P} : Finset ι) ∈ powersetCard j (univ : Finset ι) := by
  intro f hf
  rw [mem_powersetCard]
  exact ⟨subset_univ _, (mem_filter.1 hf).2⟩

/-- Functions into `P ∪ Q` with exactly `j` values in `P`. -/
theorem card_filter_count_eq (P Q : Finset α) (hPQ : Disjoint P Q) (j : ℕ) :
    #{f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j} =
      (Fintype.card ι).choose j * (#P ^ j * #Q ^ (Fintype.card ι - j)) := by
  rw [card_eq_sum_card_fiberwise (filter_count_maps P Q j)]
  have hfib : ∀ T ∈ powersetCard j (univ : Finset ι),
      #{f ∈ ({f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}) |
        ({i | f i ∈ P} : Finset ι) = T} = #P ^ j * #Q ^ (Fintype.card ι - j) := by
    intro T hT
    rw [filter_count_fiber P Q hPQ hT, card_piFinset_ite, (mem_powersetCard.1 hT).2]
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- A sum over the functions into `P ∪ Q` with exactly `j` values in `P`, split by the set of
`P`-positions. -/
theorem sum_filter_count {M : Type*} [AddCommMonoid M] (P Q : Finset α) (hPQ : Disjoint P Q)
    (j : ℕ) (F : (ι → α) → M) :
    ∑ f ∈ {f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}, F f =
      ∑ T ∈ powersetCard j (univ : Finset ι),
        ∑ f ∈ Fintype.piFinset fun i => if i ∈ T then P else Q, F f := by
  rw [← sum_fiberwise_of_maps_to (filter_count_maps P Q j) F]
  exact sum_congr rfl fun T hT => by rw [filter_count_fiber P Q hPQ hT]

end Counting

/-- The shell as the functions into `{1, -1} ∪ {0}` with exactly `w` values in `{1, -1}`. -/
theorem shell_eq (d w : ℕ) [NeZero d] : shell d w =
    {f ∈ Fintype.piFinset fun _ : Fin d => ({1, -1} : Finset ℤ) ∪ {0} |
      #{i | f i ∈ ({1, -1} : Finset ℤ)} = w} := by
  ext c
  rw [mem_shell, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, ?_⟩
    · rcases h1 i with h | h | h <;> simp [h]
    · rw [← h2]
      congr 1
      ext i
      rcases h1 i with h | h | h <;> simp [h]
  · rintro ⟨h1, h2⟩
    have h1' (i : Fin d) : c i = 0 ∨ c i = 1 ∨ c i = -1 := by
      have := h1 i
      simp only [mem_union, mem_insert, mem_singleton] at this
      tauto
    refine ⟨h1', ?_⟩
    rw [← h2]
    congr 1
    ext i
    rcases h1' i with h | h | h <;> simp [h]

/-- The shell has `C(d, w)·2^w` elements. -/
theorem card_shell (d w : ℕ) [NeZero d] : #(shell d w) = d.choose w * 2 ^ w := by
  rw [shell_eq, card_filter_count_eq (ι := Fin d) ({1, -1} : Finset ℤ) {0} (by decide) w]
  simp

/-! ### The filtered pool

A pool is `b` candidate words, uniform and independent. `Acc` is the set of accepted words. The
pool runs out when fewer than `k` candidates are accepted. -/

section Pool

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The pools of `b` candidates with fewer than `k` accepted ones. -/
def poolFail (Acc : Finset Ω) (b k : ℕ) : Finset (Fin b → Ω) := {ω | #{i | ω i ∈ Acc} < k}

/-- The number of pools of `b` candidates out of `N` words with fewer than `k` in a fixed set of
`m` words: `Σ_{j<k} C(b, j) m^j (N - m)^(b - j)`. -/
def failNum (N m b k : ℕ) : ℕ := ∑ j ∈ range k, b.choose j * (m ^ j * (N - m) ^ (b - j))

theorem card_poolFail_eq (Acc : Finset Ω) (b k : ℕ) :
    #(poolFail Acc b k) = failNum (Fintype.card Ω) #Acc b k := by
  have hmap : ∀ ω ∈ poolFail Acc b k, #{i | ω i ∈ Acc} ∈ range k := fun ω hω =>
    mem_range.2 (mem_filter.1 hω).2
  rw [card_eq_sum_card_fiberwise hmap]
  unfold failNum
  refine sum_congr rfl fun j hj => ?_
  have h := card_filter_count_eq (ι := Fin b) Acc Accᶜ disjoint_compl_right j
  rw [Fintype.card_fin, card_compl] at h
  rw [← h]
  congr 1
  ext ω
  simp only [poolFail, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, union_compl]
  exact ⟨fun h => ⟨fun _ => trivial, h.2⟩, fun h => ⟨h.2 ▸ mem_range.1 hj, h.2⟩⟩

/-- The run-out count is antitone in the accepted set, so a lower bound `m` on the number of
accepted words gives the binomial tail at `m`. -/
theorem card_poolFail_le (Acc : Finset Ω) (b k m : ℕ) (hm : m ≤ #Acc) :
    #(poolFail Acc b k) ≤ failNum (Fintype.card Ω) m b k := by
  obtain ⟨Acc', hsub, hcard⟩ := exists_subset_card_eq hm
  rw [← hcard, ← card_poolFail_eq]
  refine card_le_card fun ω hω => ?_
  simp only [poolFail, mem_filter, mem_univ, true_and] at hω ⊢
  refine lt_of_le_of_lt (card_le_card fun i hi => ?_) hω
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hsub hi

end Pool

/-- The floor `(12/25)·C(128, 31)·2^31` on the number of accepted words. -/
def accFloor : ℕ := 12 * (Nat.choose 128 31 * 2 ^ 31) / 25

theorem accFloor_eq : 25 * accFloor = 12 * (Nat.choose 128 31 * 2 ^ 31) := by decide +kernel

/-- Pool of 172 candidates of 130 bits, 8 masks (L4): run-out at most `2^-79`. The exact value
is `2^-80.13`. -/
theorem failNum_L4 : failNum (2 ^ 130) accFloor 172 8 * 2 ^ 79 ≤ (2 ^ 130) ^ 172 := by
  decide +kernel

/-- Pool of 165 candidates, 7 masks (L5): run-out at most `2^-79`. The exact value is
`2^-79.65`. -/
theorem failNum_L5 : failNum (2 ^ 130) accFloor 165 7 * 2 ^ 79 ≤ (2 ^ 130) ^ 165 := by
  decide +kernel

/-- Pool of 151 candidates, 5 masks (T): run-out at most `2^-79`. The exact value is
`2^-79.09`. -/
theorem failNum_T : failNum (2 ^ 130) accFloor 151 5 * 2 ^ 79 ≤ (2 ^ 130) ^ 151 := by
  decide +kernel

/-! ## 6. The acceptance rate: `α ≥ 12/25` from a dual polynomial

The certificate is a polynomial `Q` of degree 30 in `x = |c(ω)|²` with `Q ≥ 0` on `[0, 31²]` and
`Q ≥ 1` on `[(13 - 351·2^-48)², 31²]`, and the moments `E|c(ω)|^(2k)`, `k ≤ 30`, over the shell
(`certificate.py`; Akita Appendix H.2). Then `Pr[|c(ω)| ≥ 13 - 351·2^-48] ≤ E Q(|c(ω)|²)`, and
the 128 roots come in 64 conjugate pairs with one common law.

Polynomials are lists of natural numbers, lowest degree first; a signed polynomial is a pair
(positive parts, negative parts), so that the kernel only does natural-number arithmetic. -/

section Positivity

/-- The value of a coefficient list. -/
def pev : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * pev p x

/-- The value `Σ g_i t^i u^(n-i)` of a homogeneous form given by its coefficient list. -/
def hev : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | g :: γ, t, u => g * u ^ γ.length + t * hev γ t u

/-- The homogenisation `Σ c_k y^k v^(n-k)` of a coefficient list. -/
def hom : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: p, y, v => c * v ^ p.length + y * hom p y v

def mulLinAux (a b : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [b * prev]
  | prev, g :: γ => (b * prev + a * g) :: mulLinAux a b g γ

/-- The coefficients of `(b t + a u) · γ(t, u)`. -/
def mulLin (a b : ℕ) (γ : List ℕ) : List ℕ := mulLinAux a b 0 γ

/-- The coefficients of `c · l + l'` for two forms of the same degree. -/
def addScaled (c : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: l, y :: l' => (c * x + y) :: addScaled c l l'
  | _, _ => []

/-- The coefficients in `t^i u^(n-i)` of `Σ_k p_k (b t + a u)^k (D t + D u)^(n-k)`, and those of
`(D t + D u)^(n+1)`. For `t + u = 1` the first is `D^n · p((a u + b t)/D)`, so its coefficients
are the Bernstein coefficients of `p` on `[a/D, b/D]` up to positive factors. -/
def formPw (a b D : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [1])
  | c :: p =>
    let r := formPw a b D p
    (addScaled c r.2 (mulLin a b r.1), mulLin D D r.2)

/-- Coefficientwise `≤` of two lists of the same length. -/
def leAll : List ℕ → List ℕ → Bool
  | x :: l, y :: l' => decide (x ≤ y) && leAll l l'
  | [], [] => true
  | _, _ => false

/-- The Bernstein coefficients of `pn` on `[a/D, b/D]` are at most those of `pp`. -/
def checkIv (a b D : ℕ) (pp pn : List ℕ) : Bool :=
  leAll (formPw a b D pn).1 (formPw a b D pp).1

/-- Every interval between consecutive breakpoints passes `checkIv`. -/
def checkCover (D : ℕ) (pp pn : List ℕ) : List ℕ → Bool
  | a :: b :: rest => decide (a < b) && checkIv a b D pp pn && checkCover D pp pn (b :: rest)
  | _ => true

theorem length_mulLinAux (a b prev : ℕ) (γ : List ℕ) :
    (mulLinAux a b prev γ).length = γ.length + 1 := by
  induction γ generalizing prev with
  | nil => rfl
  | cons g γ ih => simp [mulLinAux, ih]

theorem hev_mulLinAux (a b prev : ℕ) (γ : List ℕ) (t u : ℝ) :
    hev (mulLinAux a b prev γ) t u = b * prev * u ^ γ.length + (b * t + a * u) * hev γ t u := by
  induction γ generalizing prev with
  | nil => simp [mulLinAux, hev]
  | cons g γ ih =>
    simp only [mulLinAux, hev, ih, length_mulLinAux, List.length_cons]
    push_cast
    ring

theorem hev_mulLin (a b : ℕ) (γ : List ℕ) (t u : ℝ) :
    hev (mulLin a b γ) t u = (b * t + a * u) * hev γ t u := by
  rw [mulLin, hev_mulLinAux]
  simp

theorem length_addScaled (c : ℕ) (l l' : List ℕ) (h : l.length = l'.length) :
    (addScaled c l l').length = l.length := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [addScaled]
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' => simp [addScaled, ih l' (by simpa using h)]

theorem hev_addScaled (c : ℕ) (l l' : List ℕ) (h : l.length = l'.length) (t u : ℝ) :
    hev (addScaled c l l') t u = c * hev l t u + hev l' t u := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp [addScaled, hev]
    | cons y l' => simp at h
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      have h' : l.length = l'.length := by simpa using h
      simp only [addScaled, hev, ih l' h', length_addScaled c l l' h', h']
      push_cast
      ring

theorem formPw_spec (a b D : ℕ) (p : List ℕ) (t u : ℝ) :
    (formPw a b D p).1.length = p.length ∧ (formPw a b D p).2.length = p.length + 1 ∧
      hev (formPw a b D p).2 t u = (D * t + D * u) ^ p.length ∧
      hev (formPw a b D p).1 t u = hom p (b * t + a * u) (D * t + D * u) := by
  induction p with
  | nil => simp [formPw, hev, hom]
  | cons c p ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hl : (formPw a b D p).2.length = (mulLin a b (formPw a b D p).1).length := by
      rw [mulLin, length_mulLinAux, h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [formPw]
      rw [length_addScaled _ _ _ hl, h2, List.length_cons]
    · simp only [formPw]
      rw [mulLin, length_mulLinAux, h2, List.length_cons]
    · simp only [formPw]
      rw [hev_mulLin, h3, List.length_cons, pow_succ]
      ring
    · simp only [formPw]
      rw [hev_addScaled _ _ _ hl, hev_mulLin, h3, h4, hom]

theorem hev_le_of_leAll (N P : List ℕ) (h : leAll N P = true) {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) : N.length = P.length ∧ hev N t u ≤ hev P t u := by
  induction N generalizing P with
  | nil =>
    cases P with
    | nil => simp [hev]
    | cons y P => simp [leAll] at h
  | cons x N ih =>
    cases P with
    | nil => simp [leAll] at h
    | cons y P =>
      simp only [leAll, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, hle⟩ := ih P h.2
      have hxy : (x : ℝ) ≤ y := by exact_mod_cast h.1
      refine ⟨by simp [hl], ?_⟩
      simp only [hev, hl]
      have h1 : (x : ℝ) * u ^ P.length ≤ y * u ^ P.length :=
        mul_le_mul_of_nonneg_right hxy (pow_nonneg hu _)
      have h2 : t * hev N t u ≤ t * hev P t u := mul_le_mul_of_nonneg_left hle ht
      linarith

theorem hom_mul (p : List ℕ) (x v : ℝ) : hom p (x * v) v * v = v ^ p.length * pev p x := by
  induction p with
  | nil => simp [hom, pev]
  | cons c p ih =>
    simp only [hom, pev, List.length_cons]
    linear_combination x * v * ih

theorem pev_le_of_checkIv {a b D : ℕ} {pp pn : List ℕ} (hD : 0 < D) (hab : a < b)
    (hlen : pn.length = pp.length) (h : checkIv a b D pp pn = true) {x : ℝ}
    (h1 : (a : ℝ) ≤ D * x) (h2 : (D : ℝ) * x ≤ b) : pev pn x ≤ pev pp x := by
  have hba : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((D : ℝ) * x - a) / (b - a) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (by linarith) hba.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hba]
    linarith
  have hy : (b : ℝ) * t + a * (1 - t) = D * x := by
    rw [ht]
    field_simp
    ring
  have hle := (hev_le_of_leAll _ _ h ht0 (by linarith : (0 : ℝ) ≤ 1 - t)).2
  rw [(formPw_spec a b D pn t (1 - t)).2.2.2, (formPw_spec a b D pp t (1 - t)).2.2.2, hy,
    show (D : ℝ) * t + D * (1 - t) = D by ring, mul_comm (D : ℝ) x] at hle
  have hn := hom_mul pn x D
  have hp := hom_mul pp x D
  rw [hlen] at hn
  have hmul : (D : ℝ) ^ pp.length * pev pn x ≤ (D : ℝ) ^ pp.length * pev pp x := by
    rw [← hn, ← hp]
    exact mul_le_mul_of_nonneg_right hle hDr.le
  exact le_of_mul_le_mul_left hmul (pow_pos hDr _)

theorem pev_le_of_checkCover_aux {D : ℕ} {pp pn : List ℕ} (hD : 0 < D)
    (hlen : pn.length = pp.length) (a : ℕ) (pts : List ℕ)
    (h : checkCover D pp pn (a :: pts) = true) {x : ℝ} (h1 : (a : ℝ) < D * x)
    (h2 : ∃ c ∈ a :: pts, (D : ℝ) * x ≤ c) : pev pn x ≤ pev pp x := by
  induction pts generalizing a with
  | nil =>
    obtain ⟨c, hc, hx⟩ := h2
    rw [List.mem_singleton] at hc
    subst hc
    exact absurd h1 (not_lt.2 hx)
  | cons b rest ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hxb : (D : ℝ) * x ≤ b
    · exact pev_le_of_checkIv hD h.1.1 hlen h.1.2 h1.le hxb
    · refine ih b h.2 (lt_of_not_ge hxb) ?_
      obtain ⟨c, hc, hx⟩ := h2
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd (hx.trans_lt h1) (lt_irrefl _)
      · exact ⟨c, hc, hx⟩

/-- A passing cover proves `pn ≤ pp` on `[a/D, c/D]` for the first breakpoint `a` and every
later breakpoint `c`. -/
theorem pev_le_of_checkCover {D : ℕ} {pp pn : List ℕ} (hD : 0 < D)
    (hlen : pn.length = pp.length) (a b : ℕ) (rest : List ℕ)
    (h : checkCover D pp pn (a :: b :: rest) = true) {x : ℝ} (h1 : (a : ℝ) ≤ D * x)
    (h2 : ∃ c ∈ b :: rest, (D : ℝ) * x ≤ c) : pev pn x ≤ pev pp x := by
  have h' := h
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h'
  by_cases hxb : (D : ℝ) * x ≤ b
  · exact pev_le_of_checkIv hD h'.1.1 hlen h'.1.2 h1 hxb
  · exact pev_le_of_checkCover_aux hD hlen b rest h'.2 (lt_of_not_ge hxb) h2

/-- The form of `pev_le_of_checkCover` used on a literal list of breakpoints. -/
theorem pev_le_of_checkCover' {D : ℕ} {pp pn : List ℕ} (hD : 0 < D)
    (hlen : pn.length = pp.length) (pts : List ℕ) (h : checkCover D pp pn pts = true) {x : ℝ}
    (a c : ℕ) (ha : pts.head? = some a) (hc : c ∈ pts.tail) (h1 : (a : ℝ) ≤ D * x)
    (h2 : (D : ℝ) * x ≤ c) : pev pn x ≤ pev pp x := by
  cases pts with
  | nil => simp at ha
  | cons a' t =>
    cases t with
    | nil => simp at hc
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      exact pev_le_of_checkCover hD hlen a' b rest h h1 ⟨c, hc, h2⟩

end Positivity

/-! ### The dual polynomial of the certificate

`(dualPos - dualNeg) / dualDen` is the published degree-30 dual
`Q(x) = Σ_j r_j T_j(2x/961 - 1)` of `refs/cert_d128_w31_gamma13.json` in the power basis.
`cover0` and `cover1` are breakpoints, over the denominators `cover0Den` and `cover1Den`, of
subdivisions of `[0, 961]` and of `[(13 - 351·2^-48)², 961]`. Produced by `filter/gen_alpha.py`;
Lean rechecks every interval. -/

section Dual

/-- Add a constant to a coefficient list. -/
def addConst (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | c :: p => (c + m) :: p

theorem pev_addConst (m : ℕ) (p : List ℕ) (x : ℝ) : pev (addConst m p) x = pev p x + m := by
  cases p with
  | nil => simp [addConst, pev]
  | cons c p =>
    simp only [addConst, pev]
    push_cast
    ring

def dualPos : List ℕ :=
  [217414267473139513848928020981172988792565350250073662912863482976280429830786874822981946217994128422565724671340729151200558763910994213014199850333186329759406071611, 338908117060422661377866391432967251621989356609035567096903933761489174290963106083026452564813135371035788549508212752745952519608351698894026581784280432640000000000, 0, 38605533227563576278242883922832621654720040351187165396949038615443090370415102608141432949909726897576820458906594565668945397607253226392613609434943324160000000000, 0, 310831204731413472074622861866321764752135038275320340450826712579575271416891724120076900656917206718002558173523570203111043861421101971515116260373299200000000000, 0, 474870518983381354097747226754166636823278517221723851834749499814065712228650939157632321039629793747035584250301342607158903142349428973642923187896320000000000, 0, 202962873636300708972543637451934526829447784361025282355829189581062484419787865589580402920356785211489915657215281106316196548848797715815695646720000000000, 0, 30052906289738170473599246957153715709809270162159683022393884572906704299281609398197765672987961961892548256556211400973484199915376543478579200000000000, 0, 1765363646761094573047495467992691110442683349309373118940876457072706988296113244076977147339925273873609068029394920370397277510072260362240000000000, 0, 45031985126822293835012540924123485473879996931901667804154784849108850415917608418429637088770337131588427523924660588070851128024104960000000000, 0, 528625070525531647984755984866013331070526828067501754397170291799407904355638752840643974750398970364817785285257989435644717301760000000000, 0, 2944088774960044221619339747586977272846638452694375900546902276637507316388544136667791933488606159795780608443270610529812480000000000, 0, 7803394703096521035402616328622479143089358723786655508327083290549040724704584532566387328857549439323261969520635412480000000000, 0, 9556580218368278778859906687718389292823635768205024745475410958758326698193989086344516742305886676044096649297920000000000, 0, 5000681780776799884039142411165001637614536350779738230168206280020841138474692051934744399136120615343226880000000000, 0, 941245524785177824755244167511639508813640082138859965118057609189384779170580271594785152162468986880000000000, 0, 41203776386109208965702628504727947452886294357701900999709884545021883693459419401647837675520000000000, 0]

def dualNeg : List ℕ :=
  [0, 0, 180342203465334911185091084870323705752180858821956683724634307454199599420310610766837111915144331664848188951604680230279553776418641187801607666853761515520000000000, 0, 4424615664053571026048292290517794964870617036418396174955245866106284931554967872112126231734538532968434465004989714574883014664485497623634134866644172800000000000, 0, 14508038949443102248914877241848907990161367715154007383198139492524528464512087898642571567177475772970558628675464938262145014808272772351390840552161280000000000, 0, 11331111477931422716068468444970127494780103759217324391941879106533002713074858326669567747383312187850761128466176875225094202244342905165765138186240000000000, 0, 2792271080039599702816972803055451182426513013262179876711812228640683462474156617635540939757559412402885356374361037172023791874572760522235576320000000000, 0, 256877594475038320777715853967973077312927097922558347957735985606000435509509565109324561830614431717567827892015806696823840748841988333240320000000000, 0, 9853510992949453236714316730041997884397019485230109187816036602667984207770534651853812963392340602040285948547231006314008008131755376640000000000, 0, 169578015369495902569483642732162204316730484356050922483416047683372635922763631789171437881886376349048219391723594959582523083980800000000000, 0, 1368206102738231382548245011880326781527974506105055676625226166784420453230617707825175755807450242054851083567728114421622374400000000000, 0, 5264373191970394244333211783765466523890117210188679666815893094505098330058796679350619484605885961694828733494911723110400000000000, 0, 9543392758847213733151638273286876795332573204264072223700496160606746018410746727139835672787490522884000325870551040000000000, 0, 7747281478667693318399492902111743247745060416896438523385974290043403486293375603308236668562932652179749601280000000000, 0, 2507852597797524040761214500014289954399674745863123777571396891693949607858862780934243137157279388794880000000000, 0, 248628510189757335249557571022828637962096130381562633759818088812732706246123328857965862689177600000000000, 0, 3221606231955471826272900852413274609112904065154690347569570881466989906627157165667778560000000000]

def dualDen : ℕ := 708744733874176823325584856815109134343770558204257295548482262786464456532715657163502532224376690925816854619861291552463884285312162381626991488684665455247360000000000

def cover0Den : ℕ := 256

def cover0 : List ℕ :=
  [0, 7688, 15376, 23064, 30752, 61504, 92256, 107632, 123008, 138384, 142228, 146072, 153760, 169136, 172980, 176824, 184512, 192200, 196044, 199888, 215264, 219108, 222952, 230640, 232562, 234484, 238328, 242172, 243133, 244094, 246016]

def cover1Den : ℕ := 324518553658426726783156020576256

def cover1 : List ℕ :=
  [54843635568263595264702325896515584, 70907303974356375838071739013844736, 72915262525117973409742915653510880, 74923221075879570981414092293177024, 78939138177402766124756445572509312, 86970972380449156411441152131173888, 95002806583495546698125858689838464, 97010765134257144269797035329504608, 98014744409637943055632623649337680, 99018723685018741841468211969170752, 103034640786541936984810565248503040, 119098309192634717558179978365832192, 123114226294157912701522331645164480, 125122184844919510273193508284830624, 125624174482609909666111302444747160, 125875169301455109362570199524705428, 126126164120300309059029096604663696, 127130143395681107844864684924496768, 135161977598727498131549391483161344, 151225646004820278704918804600490496, 167289314410913059278288217717819648, 175321148613959449564972924276484224, 176325127889340248350808512596317296, 176827117527030647743726306756233832, 176952614936453247591955755296212966, 177078112345875847440185203836192100, 177329107164721047136644100916150368, 179337065715482644708315277555816512, 183352982817005839851657630835148800, 215480319629191400998396457069807104, 219496236730714596141738810349139392, 219998226368404995534656604509055928, 220249221187250195231115501589014196, 220311969891961495155230225859003763, 220374718596672795079344950128993330, 220500216006095394927574398668972464, 221504195281476193713409986988805536, 223512153832237791285081163628471680, 231543988035284181571765870187136256, 247607656441376962145135283304465408, 251623573542900157288477636583797696, 252125563180590556681395430743714232, 252376557999435756377854327823672500, 252502055408858356226083776363651634, 252564804113569656150198500633641201, 252627552818280956074313224903630768, 253631532093661754860148813223463840, 255639490644423352431819989863129984, 263671324847469742718504696421794560, 271703159050516133005189402980459136, 275719076152039328148531756259791424, 277727034702800925720202932899457568, 277978029521646125416661829979415836, 278040778226357425340776554249405403, 278103526931068725264891278519394970, 278229024340491325113120727059374104, 278731013978181724506038521219290640, 279734993253562523291874109539123712, 295798661659655303865243522656452864, 296300651297345703258161316816369400, 296551646116190902954620213896327668, 296614394820902202878734938166317235, 296677143525613502802849662436306802, 296802640935036102651079110976285936, 297806620210416901436914699296119008, 299814578761178499008585875935785152, 303830495862701694151928229215117440, 307846412964224889295270582494449728, 307971910373647489143500031034428862, 308034659078358789067614755304418429, 308097407783070088991729479574407996, 308348402601915288688188376654366264, 308850392239605688081106170814282800, 309854371514986486866941759134115872, 311862330065748084438612935773782016]

def tailNum : ℕ := 13389559464908104312671466283329

def cover1Lo : ℕ := 54843635568263595264702325896515584

theorem cover0_ok : checkCover cover0Den dualPos dualNeg cover0 = true := by decide +kernel

theorem cover1_ok : checkCover cover1Den dualPos (addConst dualDen dualNeg) cover1 = true := by
  decide +kernel

end Dual

/-! ### From the dual polynomial to the size of the inner set -/

section Tail

variable {d : ℕ} [NeZero d]

/-- `ω^v · (act u v c)(ω^u) = c(ω)`: the explicit form of `eval_act`. -/
theorem eval_act_pow (u v : ℕ) (hu : Nat.Coprime u d) (c : Fin d → ℤ) {ω : ℂ}
    (hω : ω ^ d = -1) : ω ^ v * eval (act u v c) (ω ^ u) = eval c ω := by
  unfold eval
  rw [mul_sum]
  have hterm (i : Fin d) : ω ^ v * ((act u v c i : ℂ) * (ω ^ u) ^ (i : ℕ)) =
      (c (perm u v i) : ℂ) * ω ^ ((perm u v i : Fin d) : ℕ) := by
    have h := nega_mul_pow c hω (u * i + v)
    have hpow : ω ^ (u * i + v) = (ω ^ u) ^ (i : ℕ) * ω ^ v := by rw [pow_add, pow_mul]
    rw [hpow] at h
    refine Eq.trans ?_ h
    unfold act
    ring
  simp_rw [hterm]
  exact (perm_bijective u v hu).sum_comp fun j => (c j : ℂ) * ω ^ (j : ℕ)

theorem shell_invariant (w : ℕ) : Invariant (shell d w) := fun u v hu _ hc =>
  mem_shell.2 ((mem_shell.1 hc).act u v hu.coprime_mul_left_right)

/-- All roots `ω^u`, `u` odd, see the same law of `|c(·)|` over the shell. -/
theorem sum_shell_eval_pow {M : Type*} [AddCommMonoid M] (w u : ℕ) (hu : Nat.Coprime u (2 * d))
    {ω : ℂ} (hω : ω ^ d = -1) (F : ℝ → M) :
    ∑ c ∈ shell d w, F ‖eval c (ω ^ u)‖ = ∑ c ∈ shell d w, F ‖eval c ω‖ := by
  rw [← (shell_invariant w).sum_comp u 0 hu fun c => F ‖eval c (ω ^ u)‖]
  refine sum_congr rfl fun c _ => ?_
  have h := eval_act_pow u 0 hu.coprime_mul_left_right c hω
  rw [pow_zero, one_mul] at h
  rw [h]

omit [NeZero d] in
theorem oddRoot_eq_pow (k : ℕ) : oddRoot d k = oddRoot d 0 ^ (2 * k + 1) := by
  unfold oddRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem coprime_odd_two_pow (e n : ℕ) : Nat.Coprime (2 * n + 1) (2 * 2 ^ e) := by
  rw [← pow_succ']
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ⟨n, rfl⟩)

theorem norm_eval_le {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1) :
    ‖eval c ω‖ ≤ w := by
  unfold eval
  refine (norm_sum_le _ _).trans ?_
  rw [← hc.2, card_filter]
  push_cast
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_pow, norm_eq_one_of_pow_eq_neg_one hω, one_pow, mul_one]
  rcases hc.1 i with h | h | h <;> simp [h]

omit [NeZero d] in
theorem eval_conj (c : Fin d → ℤ) (ω : ℂ) :
    eval c ((starRingEnd ℂ) ω) = (starRingEnd ℂ) (eval c ω) := by
  unfold eval
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_intCast]

omit [NeZero d] in
theorem conj_ne_self (hd : Even d) {ω : ℂ} (hω : ω ^ d = -1) : (starRingEnd ℂ) ω ≠ ω := by
  intro h
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 h
  have h1 : (r : ℝ) ^ d = -1 := by exact_mod_cast hω
  have h2 : 0 ≤ r ^ d := hd.pow_nonneg r
  linarith

/-- The moment `Σ_c |c(ζ)|^(2k)` over the shell, `ζ = exp(iπ/d)`. -/
noncomputable def momentSum (d w k : ℕ) [NeZero d] : ℝ :=
  ∑ c ∈ shell d w, (‖eval c (oddRoot d 0)‖ ^ 2) ^ k

/-- The inner product of two coefficient lists. -/
def dotN : List ℕ → List ℕ → ℕ
  | a :: p, b :: M => a * b + dotN p M
  | _, _ => 0

omit [NeZero d] in
theorem sum_pow_mul_pev {ι : Type*} (s : Finset ι) (y : ι → ℝ) (p M : List ℕ) (m : ℕ)
    (hlen : p.length ≤ M.length)
    (hM : ∀ j (hj : j < M.length), ∑ c ∈ s, y c ^ (m + j) = M[j]) :
    ∑ c ∈ s, y c ^ m * pev p (y c) = dotN p M := by
  induction p generalizing M m with
  | nil => simp [pev, dotN]
  | cons a p ih =>
    cases M with
    | nil => simp at hlen
    | cons b M =>
      have h0 := hM 0 (by simp)
      have hrest := ih M (m + 1) (by simpa using hlen) fun j hj => by
        have := hM (j + 1) (by simpa using hj)
        rw [show m + 1 + j = m + (j + 1) by ring]
        simpa using this
      simp only [List.getElem_cons_zero, add_zero] at h0
      simp only [pev, dotN]
      push_cast
      rw [← hrest, ← h0, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      ring

/-- **The dual bound.** If `pp - pn ≥ 0` on `[0, w²]` and `pp - pn ≥ m` on `[t², w²]`, then
`2m` times the number of shell elements outside the inner set `{ρ < t}` is at most `d` times
the sum of `(pp - pn)(|c(ζ)|²)` over the shell. The factor is `d/2`, not `d`: the roots come in
conjugate pairs, and all of them see the same law. -/
theorem card_sdiff_inner_le {e : ℕ} (hd : d = 2 ^ e) (he : e ≠ 0) (w : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (pp pn : List ℕ) (m : ℕ)
    (h0 : ∀ x : ℝ, 0 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x ≤ pev pp x)
    (h1 : ∀ x : ℝ, t ^ 2 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x + m ≤ pev pp x) :
    (2 * m * #(shell d w \ inner d w t) : ℝ) ≤
      d * ∑ c ∈ shell d w, (pev pp (‖eval c (oddRoot d 0)‖ ^ 2) -
        pev pn (‖eval c (oddRoot d 0)‖ ^ 2)) := by
  have hev : Even d := by
    rw [hd]
    exact (Nat.even_pow' he).2 even_two
  set g : ℝ → ℝ := fun y => pev pp (y ^ 2) - pev pn (y ^ 2) with hg
  have hsq {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1) :
      ‖eval c ω‖ ^ 2 ≤ (w : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le hc hω) 2
  have hnn {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1) :
      0 ≤ g ‖eval c ω‖ := by
    have := h0 _ (sq_nonneg ‖eval c ω‖) (hsq hc hω)
    simp only [hg]
    linarith
  have hbig {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1)
      (hlarge : t ≤ ‖eval c ω‖) : (m : ℝ) ≤ g ‖eval c ω‖ := by
    have := h1 _ (pow_le_pow_left₀ ht hlarge 2) (hsq hc hω)
    simp only [hg]
    linarith
  have hA : ∀ c ∈ shell d w \ inner d w t,
      (2 * m : ℝ) ≤ ∑ k : Fin d, g ‖eval c (oddRoot d k)‖ := by
    intro c hc
    rw [mem_sdiff, mem_shell, inner, mem_level] at hc
    obtain ⟨hcs, hcn⟩ := hc
    have hns : ¬ Spectral (· < t) c := fun h => hcn ⟨hcs, h⟩
    unfold Spectral at hns
    push Not at hns
    obtain ⟨ω, hω, hlarge⟩ := hns
    have hω' : (starRingEnd ℂ) ω ^ d = -1 := by
      rw [← map_pow, hω]
      simp
    obtain ⟨k1, hk1, hr1⟩ := exists_oddRoot hω
    obtain ⟨k2, hk2, hr2⟩ := exists_oddRoot hω'
    have hne : (⟨k1, hk1⟩ : Fin d) ≠ ⟨k2, hk2⟩ := by
      intro h
      have hk : k1 = k2 := congrArg Fin.val h
      rw [hk, hr2] at hr1
      exact conj_ne_self hev hω hr1
    have hsub : ({⟨k1, hk1⟩, ⟨k2, hk2⟩} : Finset (Fin d)) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun k : Fin d => g ‖eval c (oddRoot d k)‖)
      hsub fun k _ _ => hnn hcs (oddRoot_pow k)
    rw [sum_pair hne] at hle
    have b1 : (m : ℝ) ≤ g ‖eval c (oddRoot d k1)‖ := by
      rw [hr1]
      exact hbig hcs hω hlarge
    have b2 : (m : ℝ) ≤ g ‖eval c (oddRoot d k2)‖ := by
      rw [hr2, eval_conj, Complex.norm_conj]
      exact hbig hcs hω hlarge
    simp only at hle
    linarith
  have hfreq (k : Fin d) : ∑ c ∈ shell d w, g ‖eval c (oddRoot d k)‖ =
      ∑ c ∈ shell d w, g ‖eval c (oddRoot d 0)‖ := by
    rw [oddRoot_eq_pow]
    refine sum_shell_eval_pow w (2 * k + 1) ?_ (oddRoot_pow 0) g
    have hk := coprime_odd_two_pow e (k : ℕ)
    rwa [← hd] at hk
  calc (2 * m * #(shell d w \ inner d w t) : ℝ)
      = ∑ _c ∈ shell d w \ inner d w t, (2 * m : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ c ∈ shell d w \ inner d w t, ∑ k : Fin d, g ‖eval c (oddRoot d k)‖ := sum_le_sum hA
    _ ≤ ∑ c ∈ shell d w, ∑ k : Fin d, g ‖eval c (oddRoot d k)‖ :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun c hc _ =>
          sum_nonneg fun k _ => hnn (mem_shell.1 hc) (oddRoot_pow k)
    _ = ∑ k : Fin d, ∑ c ∈ shell d w, g ‖eval c (oddRoot d k)‖ := sum_comm
    _ = d * ∑ c ∈ shell d w, g ‖eval c (oddRoot d 0)‖ := by
        rw [sum_congr rfl fun k _ => hfreq k]
        simp

theorem inner_subset_shell (w : ℕ) (t : ℝ) : inner d w t ⊆ shell d w := fun _ hc =>
  mem_shell.2 (mem_level.1 hc).1

/-- The size of the inner set from the dual polynomial and the moment list `M`. -/
theorem card_inner_ge {e : ℕ} (hd : d = 2 ^ e) (he : e ≠ 0) (w : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (pp pn M : List ℕ) (m : ℕ) (hlp : pp.length ≤ M.length) (hln : pn.length ≤ M.length)
    (h0 : ∀ x : ℝ, 0 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x ≤ pev pp x)
    (h1 : ∀ x : ℝ, t ^ 2 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x + m ≤ pev pp x)
    (hM : ∀ j (hj : j < M.length), momentSum d w j = M[j]) :
    2 * m * #(shell d w \ inner d w t) + d * dotN pn M ≤ d * dotN pp M ∧
      #(shell d w \ inner d w t) + #(inner d w t) = #(shell d w) := by
  have h := card_sdiff_inner_le hd he w ht pp pn m h0 h1
  have hdot (p : List ℕ) (hl : p.length ≤ M.length) :
      ∑ c ∈ shell d w, pev p (‖eval c (oddRoot d 0)‖ ^ 2) = dotN p M := by
    have := sum_pow_mul_pev (shell d w) (fun c => ‖eval c (oddRoot d 0)‖ ^ 2) p M 0 hl
      fun j hj => by
        rw [zero_add]
        exact hM j hj
    simpa using this
  rw [sum_sub_distrib, hdot pp hlp, hdot pn hln] at h
  refine ⟨?_, ?_⟩
  · have h' : (2 * m * #(shell d w \ inner d w t) + d * dotN pn M : ℝ) ≤ d * dotN pp M := by
      linarith
    exact_mod_cast h'
  · rw [card_sdiff_of_subset (inner_subset_shell w t)]
    have := card_le_card (inner_subset_shell (d := d) w t)
    omega

end Tail

/-! ### The moments of `|c(ζ)|²` over the shell

`Σ_c |c(ζ)|^(2k)` is computed through exponential generating functions: the sum of
`exp(X·Σ_i c_i y_i)` over the signed `s`-subsets is the elementary symmetric function `e_s` of
the series `exp(y_i X) + exp(-y_i X)`, Newton's identities give `e_s` from the power sums, and
the power sums of `y_i = 2cos(πi/d)` are binomial coefficients (`annulus.md`, "Low frequencies
by exact moments"; `moments.py`). -/

section Egf

/-- `exp(a X)` as a formal power series. -/
noncomputable def expS (a : ℝ) : PowerSeries ℝ := PowerSeries.rescale a (PowerSeries.exp ℝ)

theorem coeff_expS (a : ℝ) (n : ℕ) : PowerSeries.coeff n (expS a) = a ^ n / n.factorial := by
  unfold expS
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem expS_zero : expS 0 = 1 := by
  unfold expS
  rw [PowerSeries.rescale_zero_apply]
  simp

theorem expS_mul (a b : ℝ) : expS a * expS b = expS (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

theorem prod_expS {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∏ i ∈ s, expS (a i) = expS (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expS_zero]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, expS_mul]

theorem expS_pow (a : ℝ) (n : ℕ) : expS a ^ n = expS (n * a) := by
  induction n with
  | zero => simp [expS_zero]
  | succ n ih =>
    rw [pow_succ, ih, expS_mul]
    congr 1
    push_cast
    ring

variable {d : ℕ} [NeZero d]

/-- The series `exp(y_i X) + exp(-y_i X)`. -/
noncomputable def coshS (y : Fin d → ℝ) (i : Fin d) : PowerSeries ℝ := expS (y i) + expS (-y i)

/-- The elementary symmetric function `e_s` of the series `coshS y i`. -/
noncomputable def esS (y : Fin d → ℝ) (s : ℕ) : PowerSeries ℝ :=
  ∑ T ∈ powersetCard s (univ : Finset (Fin d)), ∏ i ∈ T, coshS y i

/-- The power sum `p_j` of the series `coshS y i`. -/
noncomputable def psS (y : Fin d → ℝ) (j : ℕ) : PowerSeries ℝ := ∑ i, coshS y i ^ j

/-- The generating function of the linear form `Σ_i c_i y_i` over the signed `s`-subsets is
`e_s`. -/
theorem sum_shell_expS (y : Fin d → ℝ) (s : ℕ) :
    ∑ c ∈ shell d s, expS (∑ i, (c i : ℝ) * y i) = esS y s := by
  rw [shell_eq, sum_filter_count _ _ (by decide)]
  unfold esS
  refine sum_congr rfl fun T _ => ?_
  simp_rw [← prod_expS]
  rw [← prod_univ_sum (fun i : Fin d => if i ∈ T then ({1, -1} : Finset ℤ) else {0})
    fun i (x : ℤ) => expS ((x : ℝ) * y i)]
  have h (i : Fin d) : ∑ x ∈ (if i ∈ T then ({1, -1} : Finset ℤ) else {0}),
      expS ((x : ℝ) * y i) = if i ∈ T then coshS y i else 1 := by
    split_ifs
    · rw [sum_pair (by decide)]
      simp [coshS]
    · simp [expS_zero]
  simp_rw [h]
  rw [prod_ite_mem, univ_inter]

/-- `n!` times the `n`-th coefficient of `e_s` is the `n`-th moment sum of the linear form. -/
theorem sum_shell_pow (y : Fin d → ℝ) (s n : ℕ) :
    ∑ c ∈ shell d s, (∑ i, (c i : ℝ) * y i) ^ n =
      n.factorial * PowerSeries.coeff n (esS y s) := by
  rw [← sum_shell_expS, map_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [coeff_expS]
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

end Egf

section Newton

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Newton's identity for the series `coshS y i`. -/
theorem newton_esS (y : Fin d → ℝ) (s : ℕ) :
    (s : PowerSeries ℝ) * esS y s = (-1) ^ (s + 1) *
      ∑ a ∈ antidiagonal s with a.1 < s, (-1) ^ a.1 * esS y a.1 * psS y a.2 := by
  have h := congrArg (MvPolynomial.aeval (R := ℤ) (coshS y))
    (MvPolynomial.mul_esymm_eq_sum (Fin d) ℤ s)
  simpa [MvPolynomial.esymm, MvPolynomial.psum, esS, psS, map_sum, map_prod] using h

/-- The sign moments `Σ_m C(j, m) (2m - j)^n` of `moments.py`. -/
noncomputable def sigmaR (j n : ℕ) : ℝ :=
  ∑ m ∈ range (j + 1), (j.choose m : ℝ) * ((2 * m : ℝ) - j) ^ n

omit [NeZero d] in
theorem coeff_coshS_pow (y : Fin d → ℝ) (i : Fin d) (j n : ℕ) :
    PowerSeries.coeff n (coshS y i ^ j) = sigmaR j n * y i ^ n / n.factorial := by
  unfold coshS sigmaR
  rw [add_pow, map_sum, sum_mul, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [expS_pow, expS_pow, expS_mul, mul_comm, ← nsmul_eq_mul, map_nsmul, coeff_expS,
    nsmul_eq_mul, Nat.cast_sub hmj,
    show (m : ℝ) * y i + ((j : ℝ) - m) * -y i = ((2 * m : ℝ) - j) * y i by ring, mul_pow]
  ring

omit [NeZero d] in
theorem coeff_psS (y : Fin d → ℝ) (j n : ℕ) :
    PowerSeries.coeff n (psS y j) = sigmaR j n * (∑ i, y i ^ n) / n.factorial := by
  unfold psS
  rw [map_sum, mul_sum, sum_div]
  exact sum_congr rfl fun i _ => coeff_coshS_pow y i j n

theorem sigmaR_odd (j : ℕ) {n : ℕ} (hn : Odd n) : sigmaR j n = 0 := by
  unfold sigmaR
  have h := sum_range_reflect (fun m => (j.choose m : ℝ) * ((2 * m : ℝ) - j) ^ n) (j + 1)
  have hneg : ∀ m ∈ range (j + 1), (j.choose (j + 1 - 1 - m) : ℝ) *
      ((2 * ((j + 1 - 1 - m : ℕ) : ℝ)) - j) ^ n = -((j.choose m : ℝ) * ((2 * m : ℝ) - j) ^ n) := by
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [Nat.add_sub_cancel, Nat.choose_symm hmj, Nat.cast_sub hmj,
      show (2 * ((j : ℝ) - m) - j) = -((2 * m : ℝ) - j) by ring, hn.neg_pow]
    ring
  rw [sum_congr rfl hneg, sum_neg_distrib] at h
  linarith

end Newton

section Roots

variable {d : ℕ} [NeZero d]

theorem zeta_primitive : IsPrimitiveRoot (oddRoot d 0) (2 * d) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h := Complex.isPrimitiveRoot_exp (2 * d) (by have := NeZero.ne d; omega)
  have he : oddRoot d 0 = Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ)) := by
    unfold oddRoot
    congr 1
    push_cast
    field_simp
    ring
  rw [he]
  exact h

theorem zeta_mul_conj : oddRoot d 0 * (starRingEnd ℂ) (oddRoot d 0) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eq_neg_one (oddRoot_pow 0)]
  simp

theorem zeta_pow_mul_conj_ne_one {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d) (hab : a ≠ b) :
    oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b ≠ 1 := by
  intro h
  have h2 : oddRoot d 0 ^ a = oddRoot d 0 ^ b := by
    have h3 : oddRoot d 0 ^ a * ((starRingEnd ℂ) (oddRoot d 0) ^ b * oddRoot d 0 ^ b) =
        oddRoot d 0 ^ b := by rw [← mul_assoc, h, one_mul]
    rwa [← mul_pow, mul_comm ((starRingEnd ℂ) (oddRoot d 0)), zeta_mul_conj, one_pow,
      mul_one] at h3
  exact hab (zeta_primitive.pow_inj ha hb h2)

theorem sum_zeta_pow {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d) (hev : Even (a + b)) :
    ∑ i : Fin d, (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) ^ (i : ℕ) =
      if a = b then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) ^ i) d]
  split_ifs with h
  · subst h
    rw [← mul_pow, zeta_mul_conj]
    simp
  · rw [geom_sum_eq (zeta_pow_mul_conj_ne_one ha hb h)]
    have hconj : (starRingEnd ℂ) (oddRoot d 0) ^ d = -1 := by
      rw [← map_pow, oddRoot_pow]
      simp
    have hone : (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) ^ d = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, oddRoot_pow,
        hconj, ← pow_add, hev.neg_one_pow]
    rw [hone]
    simp

/-- `y_i = 2cos(πi/d)`, twice the real part of `ζ^i`. -/
noncomputable def yv (d : ℕ) (i : Fin d) : ℝ := 2 * (oddRoot d 0 ^ (i : ℕ)).re

omit [NeZero d] in
theorem yv_cast (i : Fin d) : ((yv d i : ℝ) : ℂ) =
    oddRoot d 0 ^ (i : ℕ) + (starRingEnd ℂ) (oddRoot d 0) ^ (i : ℕ) := by
  unfold yv
  rw [← map_pow, Complex.add_conj]

/-- The power sums of the `y_i`: `Σ_i y_i^(2l) = d·C(2l, l)` for `l < d`. -/
theorem sum_yv_pow {l : ℕ} (hl : l < d) :
    ∑ i, yv d i ^ (2 * l) = d * ((2 * l).choose l : ℝ) := by
  have hc : ((∑ i, yv d i ^ (2 * l) : ℝ) : ℂ) = ((d * ((2 * l).choose l : ℝ) : ℝ) : ℂ) := by
    push_cast
    simp_rw [yv_cast, add_pow]
    rw [sum_comm]
    have hterm : ∀ m ∈ range (2 * l + 1), ∑ i : Fin d, (oddRoot d 0 ^ (i : ℕ)) ^ m *
        ((starRingEnd ℂ) (oddRoot d 0) ^ (i : ℕ)) ^ (2 * l - m) * ((2 * l).choose m : ℂ) =
        if m = l then (d : ℂ) * ((2 * l).choose l : ℂ) else 0 := by
      intro m hm
      have hm' : m ≤ 2 * l := Nat.lt_succ_iff.1 (mem_range.1 hm)
      rw [← sum_mul]
      have hpw (i : Fin d) : (oddRoot d 0 ^ (i : ℕ)) ^ m *
          ((starRingEnd ℂ) (oddRoot d 0) ^ (i : ℕ)) ^ (2 * l - m) =
          (oddRoot d 0 ^ m * (starRingEnd ℂ) (oddRoot d 0) ^ (2 * l - m)) ^ (i : ℕ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (i : ℕ) m,
          mul_comm (i : ℕ) (2 * l - m)]
      simp_rw [hpw]
      rw [sum_zeta_pow (by omega) (by omega) ⟨l, by omega⟩]
      by_cases h : m = l
      · subst h
        simp [show 2 * m - m = m by omega]
      · have h' : m ≠ 2 * l - m := by omega
        simp [h, h']
    have hmem : l ∈ range (2 * l + 1) := mem_range.2 (by omega)
    rw [sum_congr rfl hterm, sum_ite_eq' (range (2 * l + 1)) l]
    simp only [hmem, ↓reduceIte]
  exact_mod_cast hc

/-- Rotation by `ζ` kills the mixed moments `Σ_c c(ζ)^a conj(c(ζ))^b`, `a ≠ b`. -/
theorem sum_shell_eval_pow_conj (w : ℕ) {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d)
    (hab : a ≠ b) :
    ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a * (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b =
      0 := by
  have hinv := (shell_invariant w).sum_comp 1 1 (Nat.coprime_one_left _) fun c : Fin d → ℤ =>
    eval c (oddRoot d 0) ^ a * (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b
  have hc (c : Fin d → ℤ) : eval c (oddRoot d 0) ^ a * (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b =
      (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) *
        (eval (act 1 1 c) (oddRoot d 0) ^ a *
          (starRingEnd ℂ) (eval (act 1 1 c) (oddRoot d 0)) ^ b) := by
    have h := eval_act_pow 1 1 (Nat.coprime_one_left d) c (oddRoot_pow (d := d) 0)
    rw [pow_one] at h
    rw [← h, map_mul]
    ring
  have hS : ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a *
      (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b =
      (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) *
        ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a *
          (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b := by
    conv_lhs => rw [sum_congr rfl fun c _ => hc c, ← mul_sum, hinv]
  have hne := zeta_pow_mul_conj_ne_one ha hb hab
  have hzero : (1 - oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) *
      ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a *
        (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b = 0 := by
    linear_combination hS
  rcases mul_eq_zero.1 hzero with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

/-- The even moments of the real projection `Σ_i c_i y_i = 2 Re c(ζ)` are the moments of
`|c(ζ)|²` times a central binomial coefficient, for `k < d`. -/
theorem sum_shell_proj_pow (w : ℕ) {k : ℕ} (hk : k < d) :
    ∑ c ∈ shell d w, (∑ i, (c i : ℝ) * yv d i) ^ (2 * k) =
      ((2 * k).choose k : ℝ) * momentSum d w k := by
  have hproj (c : Fin d → ℤ) : ∑ i, ((c i : ℤ) : ℂ) * ((yv d i : ℝ) : ℂ) =
      eval c (oddRoot d 0) + (starRingEnd ℂ) (eval c (oddRoot d 0)) := by
    unfold eval
    rw [map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [yv_cast, map_mul, map_pow, map_intCast]
    ring
  have hcc : ((∑ c ∈ shell d w, (∑ i, (c i : ℝ) * yv d i) ^ (2 * k) : ℝ) : ℂ) =
      ((((2 * k).choose k : ℝ) * momentSum d w k : ℝ) : ℂ) := by
    unfold momentSum
    push_cast
    simp_rw [hproj, add_pow]
    rw [sum_comm]
    have hterm : ∀ m ∈ range (2 * k + 1), ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ m *
        (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ (2 * k - m) * ((2 * k).choose m : ℂ) =
        if m = k then ((2 * k).choose k : ℂ) *
          ∑ c ∈ shell d w, ((‖eval c (oddRoot d 0)‖ : ℂ) ^ 2) ^ k else 0 := by
      intro m hm
      have hm' : m ≤ 2 * k := Nat.lt_succ_iff.1 (mem_range.1 hm)
      rw [← sum_mul]
      by_cases h : m = k
      · subst h
        simp only [↓reduceIte]
        rw [mul_comm]
        congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [show 2 * m - m = m by omega, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      · simp only [h, ↓reduceIte]
        rw [sum_shell_eval_pow_conj w (by omega) (by omega) (by omega), zero_mul]
    have hmem : k ∈ range (2 * k + 1) := mem_range.2 (by omega)
    rw [sum_congr rfl hterm, sum_ite_eq' (range (2 * k + 1)) k]
    simp only [hmem, ↓reduceIte]
  exact_mod_cast hcc

end Roots

/-! ### The moment table

`esTable[s][k] = 60!·[X^(2k)] e_s` and `psTable[j][l] = 60!·[X^(2l)] p_j` for `d = 128`,
`s, j ≤ 31`, `k, l ≤ 30`, and `moments[k] = Σ_c |c(ζ)|^(2k)` over the signed 31-subsets.
Produced by `filter/gen_alpha.py`. Lean checks the power-sum table against its closed form, the
table of `e_s` against Newton's identity, and the moments against row 31. -/

section Table

def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ l ∈ range n, f l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allTo n p && p n

theorem allTo_iff (n : ℕ) (p : ℕ → Bool) : allTo n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    rw [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

/-- The coefficient `k` of the product of two coefficient lists. -/
def cdot (u v : List ℕ) (k : ℕ) : ℕ := sumTo (k + 1) fun l => u.getD l 0 * v.getD (k - l) 0

/-- The terms of Newton's identity for row `s` with sign `+`. -/
def rowPos (A B : List (List ℕ)) (s k : ℕ) : ℕ :=
  sumTo s fun i => if (s + 1 + i) % 2 = 0 then cdot (A.getD i []) (B.getD (s - i) []) k else 0

/-- The terms of Newton's identity for row `s` with sign `-`. -/
def rowNeg (A B : List (List ℕ)) (s k : ℕ) : ℕ :=
  sumTo s fun i => if (s + 1 + i) % 2 = 1 then cdot (A.getD i []) (B.getD (s - i) []) k else 0

/-- Newton's identity `s·F·A_s = Σ_{i<s} (-1)^(s+1+i) A_i · B_(s-i)` on the coefficients
`k ≤ K`, rows `s ≤ w`. -/
def checkTable (A B : List (List ℕ)) (F w K : ℕ) : Bool :=
  allTo (w + 1) fun s => allTo (K + 1) fun k =>
    decide (s * F * (A.getD s []).getD k 0 + rowNeg A B s k = rowPos A B s k)

/-- The sign moment `Σ_m C(j, m) |2m - j|^n`. -/
def sigmaN (j n : ℕ) : ℕ := sumTo (j + 1) fun m => j.choose m * (2 * m - j + (j - 2 * m)) ^ n

/-- `B[j][l]·(2l)! = σ(j, 2l)·d·C(2l, l)·F`. -/
def checkB (B : List (List ℕ)) (d F w K : ℕ) : Bool :=
  allTo (w + 1) fun j => allTo (K + 1) fun l =>
    decide ((B.getD j []).getD l 0 * (2 * l).factorial =
      sigmaN j (2 * l) * (d * (2 * l).choose l) * F)

/-- Row 0 is the series `F`. -/
def checkRow0 (A : List (List ℕ)) (F K : ℕ) : Bool :=
  allTo (K + 1) fun k => decide ((A.getD 0 []).getD k 0 = if k = 0 then F else 0)

/-- `M[k]·F·C(2k, k) = (2k)!·A[w][k]`. -/
def checkMom (A : List (List ℕ)) (M : List ℕ) (F w K : ℕ) : Bool :=
  allTo (K + 1) fun k =>
    decide (M.getD k 0 * F * (2 * k).choose k = (2 * k).factorial * (A.getD w []).getD k 0)

theorem sigmaN_cast (j l : ℕ) : (sigmaN j (2 * l) : ℝ) = sigmaR j (2 * l) := by
  unfold sigmaN sigmaR
  rw [sumTo_eq]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  congr 1
  rcases le_total (2 * m) j with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h]
    push_cast
    rw [← (even_two_mul l).neg_pow]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h]
    push_cast
    ring

theorem coeff_neg_one_pow_mul (m n : ℕ) (f : PowerSeries ℝ) :
    PowerSeries.coeff n ((-1) ^ m * f) = (-1) ^ m * PowerSeries.coeff n f := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

theorem sum_antidiagonal_lt {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ × ℕ → M) :
    ∑ a ∈ antidiagonal s with a.1 < s, g a = ∑ i ∈ range s, g (i, s - i) := by
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  exact sum_congr rfl fun i hi => by simp [mem_range.1 hi]

theorem sum_range_even (k : ℕ) (g : ℕ → ℝ) (h : ∀ m < 2 * k + 1, Odd m → g m = 0) :
    ∑ m ∈ range (2 * k + 1), g m = ∑ l ∈ range (k + 1), g (2 * l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih fun m hm => h m (by omega), h (2 * k + 1) (by omega) ⟨k, rfl⟩, sum_range_succ (n := k + 1)]
    ring_nf

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem esS_zero (y : Fin d → ℝ) : esS y 0 = 1 := by
  unfold esS
  rw [powersetCard_zero, sum_singleton, prod_empty]

omit [NeZero d] in
/-- Newton's identity on the even coefficients. The odd coefficients of the power sums
vanish. -/
theorem newton_even (y : Fin d → ℝ) (s k : ℕ) :
    (s : ℝ) * PowerSeries.coeff (2 * k) (esS y s) =
      ∑ i ∈ range s, (-1 : ℝ) ^ (s + 1 + i) * ∑ l ∈ range (k + 1),
        PowerSeries.coeff (2 * l) (esS y i) * PowerSeries.coeff (2 * (k - l)) (psS y (s - i)) := by
  have h := congrArg (PowerSeries.coeff (2 * k)) (newton_esS y s)
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, coeff_neg_one_pow_mul, map_sum,
    sum_antidiagonal_lt, mul_sum] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, coeff_neg_one_pow_mul, ← mul_assoc, ← pow_add, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_even k (fun m => PowerSeries.coeff m (esS y i) *
      PowerSeries.coeff (2 * k - m) (psS y (s - i)))]
  · congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [Nat.mul_sub]
  · intro m hm hodd
    have ho : Odd (2 * k - m) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨k - r - 1, by omega⟩
    rw [coeff_psS, sigmaR_odd _ ho]
    simp

/-- A table that passes the three checks is the table of `F·[X^(2k)] e_s` for `y_i =
2cos(πi/d)`. -/
theorem table_spec (A B : List (List ℕ)) (F w K : ℕ) (hF : 0 < F) (hK : K < d)
    (h0 : checkRow0 A F K = true) (hB : checkB B d F w K = true)
    (hT : checkTable A B F w K = true) :
    ∀ s ≤ w, ∀ k ≤ K, (((A.getD s []).getD k 0 : ℕ) : ℝ) =
      F * PowerSeries.coeff (2 * k) (esS (yv d) s) := by
  have hFr : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  have hBr : ∀ j ≤ w, ∀ l ≤ K, (((B.getD j []).getD l 0 : ℕ) : ℝ) =
      F * PowerSeries.coeff (2 * l) (psS (yv d) j) := by
    intro j hj l hl
    have h := (allTo_iff _ _).1 ((allTo_iff _ _).1 hB j (by omega)) l (by omega)
    simp only [decide_eq_true_eq] at h
    have hr : (((B.getD j []).getD l 0 : ℕ) : ℝ) * ((2 * l).factorial : ℝ) =
        sigmaR j (2 * l) * (d * ((2 * l).choose l : ℝ)) * F := by
      rw [← sigmaN_cast]
      exact_mod_cast h
    rw [coeff_psS, sum_yv_pow (by omega : l < d)]
    have hne : ((2 * l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
    linear_combination hr
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs k hk
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have h := (allTo_iff _ _).1 h0 k (by omega)
      simp only [decide_eq_true_eq] at h
      rw [h, esS_zero, PowerSeries.coeff_one]
      by_cases hk0 : k = 0 <;> simp [hk0]
    · have h := (allTo_iff _ _).1 ((allTo_iff _ _).1 hT s (by omega)) k (by omega)
      simp only [decide_eq_true_eq] at h
      have hcast : (s : ℝ) * F * (((A.getD s []).getD k 0 : ℕ) : ℝ) =
          ∑ i ∈ range s, (-1 : ℝ) ^ (s + 1 + i) * ∑ l ∈ range (k + 1),
            (((A.getD i []).getD l 0 : ℕ) : ℝ) * (((B.getD (s - i) []).getD (k - l) 0 : ℕ) : ℝ) := by
        have h' : ((s * F * (A.getD s []).getD k 0 + rowNeg A B s k : ℕ) : ℝ) =
            ((rowPos A B s k : ℕ) : ℝ) := by exact_mod_cast h
        simp only [rowNeg, rowPos, sumTo_eq, cdot] at h'
        push_cast at h'
        rw [eq_sub_of_add_eq h', ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rcases Nat.even_or_odd (s + 1 + i) with he | ho
        · have hmod : (s + 1 + i) % 2 = 0 := Nat.even_iff.1 he
          simp [hmod, he.neg_one_pow]
        · have hmod : (s + 1 + i) % 2 = 1 := Nat.odd_iff.1 ho
          simp [hmod, ho.neg_one_pow]
      have hsub : ∑ i ∈ range s, (-1 : ℝ) ^ (s + 1 + i) * ∑ l ∈ range (k + 1),
          (((A.getD i []).getD l 0 : ℕ) : ℝ) * (((B.getD (s - i) []).getD (k - l) 0 : ℕ) : ℝ) =
          F * F * ((s : ℝ) * PowerSeries.coeff (2 * k) (esS (yv d) s)) := by
        rw [newton_even, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        have hin : ∑ l ∈ range (k + 1), (((A.getD i []).getD l 0 : ℕ) : ℝ) *
            (((B.getD (s - i) []).getD (k - l) 0 : ℕ) : ℝ) =
            F * F * ∑ l ∈ range (k + 1), PowerSeries.coeff (2 * l) (esS (yv d) i) *
              PowerSeries.coeff (2 * (k - l)) (psS (yv d) (s - i)) := by
          rw [mul_sum]
          refine sum_congr rfl fun l hl => ?_
          have hl' := mem_range.1 hl
          rw [ih i hi' (by omega) l (by omega), hBr (s - i) (by omega) (k - l) (by omega)]
          ring
        rw [hin]
        ring
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
      refine mul_left_cancel₀ (mul_ne_zero hs0 hFr) ?_
      rw [hcast, hsub]
      ring

/-- The moments of `|c(ζ)|²` over the shell from a checked table. -/
theorem momentSum_eq (A B : List (List ℕ)) (M : List ℕ) (F w K : ℕ) (hF : 0 < F) (hK : K < d)
    (h0 : checkRow0 A F K = true) (hB : checkB B d F w K = true)
    (hT : checkTable A B F w K = true) (hM : checkMom A M F w K = true) :
    ∀ k ≤ K, momentSum d w k = ((M.getD k 0 : ℕ) : ℝ) := by
  intro k hk
  have ht := table_spec A B F w K hF hK h0 hB hT w le_rfl k hk
  have hm := (allTo_iff _ _).1 hM k (by omega)
  simp only [decide_eq_true_eq] at hm
  have hm' : ((M.getD k 0 : ℕ) : ℝ) * F * ((2 * k).choose k : ℝ) =
      ((2 * k).factorial : ℝ) * (((A.getD w []).getD k 0 : ℕ) : ℝ) := by exact_mod_cast hm
  have hp := sum_shell_proj_pow w (by omega : k < d)
  rw [sum_shell_pow] at hp
  have hFr : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  have hc : ((2 * k).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  refine mul_left_cancel₀ (mul_ne_zero hFr hc) ?_
  linear_combination (-(F : ℝ)) * hp - ((2 * k).factorial : ℝ) * ht - hm'

end Table

/-! ### The certificate at `d = 128`, weight 31 -/

section Alpha

def moments : List ℕ :=
  [1046949673839956231392050469602223718400, 32455439889038643173153564557668935270400, 1972115193887489837537213052689221838438400, 176165827725898594925070002103428405683814400, 20564012009646081671814350943334383818794598400, 2940839240510804531018279200829644635384473190400, 494648739617655351017657051120072450870264274616320, 95141164657035234080728620742861832826326117074862080, 20499997004607430809235010872310625205558977086028251136, 4871252038780473794126663731424187127762050386454802071552, 1260855483177662624116941620383727189014107587078677698969600, 351964491833722361518537972416935911200383343958698339818536960, 105093766559535586020979099627243056771532919388080593613101203456, 33336271531332092837684274037018658523610062931963498153835440898048, 11168357520222851910394533798992834990916158869901999597172328176287744, 3932091983162869500989528467474971216453290498941217877557751527872921600, 1448572965908534911542491451798477737480598183976788118103332420071484030976, 556285385196337081260039673557634180444892011545093322602571435736832113901568, 221947959802521915892451118440913699813327559499519651734232787048245570851307520, 91732285653027987487072110255553583660763529205052254977667787030420398887634206720, 39171705209032606177152521368798965179491764440810007940334290119270583375146705223680, 17241836304597555505867884060975739616460953542180159594146215465977746815437469145628672, 7806208785078563116699362876450491295275150225342152026078748497953642539149111697514430464, 3628413376749097015269802506241118513431640992364446889078420492969855767938606825951157288960, 1728485490833214633634889684937608779277958251619005004643243462349876070920667121028852644577280, 842573930153933354653357731121471130263445077447066758753891095088710158990829358229392385166540800, 419686387025708265523875960150987332231724927511851609703958221968049628105990393006537977057373061120, 213329575545746178238410651216770194315288860651466649024741777692770942067115060883623456339399257620480, 110527114578959550965127119413015026316940368779979745223065244948172965249920559941999660149075176478212096, 58304601438763882289002554651426466334300934843165196936159885336023512999984867480879480006968490193376509952, 31283525586259731749020928288062997402942683246155808362523313608434378903880921125050531642679067376291036528640]

def esTable : List (List ℕ) :=
  [[8320987112741390144276341183223364380754172606361245952449277696409600000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 532543175215448969233685835726295320368267046807119740956753772570214400000000000000, 59171463912827663248187315080699480040918560756346637884083752507801600000000000000, 3698216494551728953011707192543717502557410047271664867755234531737600000000000000, 147928659782069158120468287701748700102296401890866594710209381269504000000000000, 4109129438390809947790785769493019447286011163635183186394705035264000000000000, 83859784456955305056954811622306519332367574768064962987647041536000000000000, 1310309132139926641514918931598539364568243355751015046681985024000000000000, 16176655952344773352036036192574560056398066120382901810888704000000000000, 161766559523447733520360361925745600563980661203829018108887040000000000, 1336913715069815979507110429138393393090749266147347257098240000000000, 9284123021318166524354933535683287452019092126023244840960000000000, 54935639179397435055354636305818268946858533290078371840000000000, 280283873364272627833442021968460555851319047398359040000000000, 1245706103841211679259742319859824692672529099548262400000000, 4866039468129733122108368436952440205752066795110400000000, 16837506810137484851586049954852734275958708633600000000, 51967613611535447072796450477940537888761446400000000, 143954608342203454495281026254682930439782400000000, 359886520855508636238202565636707326099456000000, 816069208289135229565085182849676476416000000, 1686093405556064523894804096796852224000000, 3187322127705225943090366912659456000000, 5533545360599350595642998112256000000, 8853672576958960953028796979609600, 13097148782483670048859167129600, 17965910538386378667845222400, 22915702217329564627353600, 27248159592544072089600, 30275732880604524544],
   [270531933009448076370712404548958022747079659778016828406030916465668915200000000000000, 541063866018896152741424809097916045494159319556033656812061832931337830400000000000000, 404732813163741216617601235151984443479882955573411003127132867153362944000000000000000, 149585460771628332691417532524008285543442121592044300570963726339722444800000000000000, 32662648079880870112999397924546112982587045537503344112014231384306483200000000000000, 4695847376122003355376145324804310736047296981623669182480886599019134976000000000000, 477579459847533495372036285273556692241369361482335530655538198018523136000000000000, 36152288518531259831273447109622829710260990952811877803826590194335744000000000000, 2115614642280068435976855987607548869716969176248742886252359563870208000000000000, 98552846938598634555328918863587681336873261448415308107655520714752000000000000, 3740767570368776644836902782144665625329759520394720052678596178739200000000000, 117913308357302599814069174653049816412466508843558058599555593666560000000000, 3135650903873349190975157084918353399890766958792634150688496025600000000000, 71291207763481216233161029706565256155378121982207335609789317120000000000, 1401617547700270562142717557359660062598742140853277252523130880000000000, 24064764336965839356242023711301812712236764999348212303344435200000000, 363935015172796788098668703958109401506066647736705843252428800000000, 4884757077351501236814058832532178125546366397853282913484800000000, 58580886359777471787067744904682580539677634478604078284800000000, 631493570988326223231761878986649475005322478881026867200000000, 6152116074456674655600594670567086936877187702647160832000000, 54430171546386658037633308608388024324581889029439488000000, 439275511143399432434561097231559495340950969909248000000, 3246908353252826799858384297759729656725826961408000000, 22062000676385230210962096218845368718649720832000000, 138273184750992031994110664880110947907542607462400, 801883050493375857674950361704744891726587494400, 4315430525728874232167037039781747659217305600, 21609589684682578867064923486470985167667200, 100940668895253746034121642405853449420800, 440857228975968191908104522208427114496],
   [22724682372793638415139841982112473910754691421353413586106596983116188876800000000000000, 68174047118380915245419525946337421732264074264060240758319790949348566630400000000000000, 84949157137667557776280629771715724323864486238484512598457534785310320230400000000000000, 58258093195869255438288295685113802867006941852511671181705035704091174502400000000000000, 24910283942475775605622324792419500430156090070370400262971527528558729625600000000000000, 7227132188270714524214333321051688459816544317692878298662907471637403140096000000000000, 1511931346532738820949549698279221202412838686581540496356148108744212873216000000000000, 238579875509311146624610196410162974905220513497894869769530439596052054016000000000000, 29390560525412616224249600701402939821494230082201696763152423027554123776000000000000, 2903968684924794842330750059418359979904328118544110985165162659060908032000000000000, 235199702360041594340306676891798309757576260662878277017644271211579965440000000000, 15896749939995686798380751928779352470412443296990895936800063110764298240000000000, 910118849320666785240976265534283476695862333402015849978173028019732480000000000, 44700379781119179715887785630836071036351527260311766926438261892055040000000000, 1904032760554798275091141854761504530379004323695773812509378860810240000000000, 71005124437763186487705506558353803580167930531317820092228098955673600000000, 2337491593064254960381904684558722228258451401209529233160070076825600000000, 68427161224316225709970270670511080851191921947084151095421409689600000000, 1792864711726665549293109085077724787702379422022093467595413913600000000, 42289626207111092255402191842270264171519051158404437816587059200000000, 902740106962428038356855984501739110231522471355334430908481536000000, 17522400076344090376726366934654835368316624812540755577929728000000, 310598430487760635086470502782357779146367230181952553222144000000, 5047661802685052983765630917834726314768554590680559648768000000, 75480533774037753703570087539010488148518563723711152128000000, 1042021447951365303219841411545668904197363731753124914790400, 13321338117682782934352448951761968196313325710098851430400, 158154873892292768554129050498851745896803400097752678400, 1748344142956048217876127111438036920482252548572774400, 18040479426745826469389145188480034753593092418764800, 174157513320616481404434317851082601827562527932416],
   [1420292648299602400946240123882029619422168213834588349131662311444761804800000000000000000, 5681170593198409603784960495528118477688672855338353396526649245779047219200000000000000000, 9908498318058643521561958659523450730771976672893269900241360692441409126400000000000000000, 10010391578916532757675337216092415235402438434515698810677752914259843481600000000000000000, 6595369710651597000969454513524925444320864619023908951835743222024581939200000000000000000, 3040542241170545067753814677869965377757011701661883764732251166064087400448000000000000000, 1031575167779450076242683067913169942356965598337207258655132116989493106442240000000000000, 267731730452433163204977920531738149580680518875281867223701066626736922296320000000000000, 54804259411933292295482766964017680442406985760595547703723132413814559997952000000000000, 9068109633604179027513221736254873422813284870829185963801742743858604670976000000000000, 1237486399086201512934884925792140793876371437506103387484782210835879559168000000000000, 141626367355053260716010656097946043306095599815258762943622477761808747724800000000000, 13786262715467915419411870440856781644048555633248230264567171598189991034880000000000, 1155235037852995356157920091762568294250765560034952342063699885050801684480000000000, 84202054148303761191463997334908267199234150002780112422245091530537697280000000000, 5386805467971481763754260968298983686052228946744713442472861475610296320000000000, 304893759775327594529203660645611112124462358838700444897205470476055347200000000, 15375604614155835377656504258678206382215520512312672737116664636846899200000000, 695198952366636784572019296178252987965927941408037859379373409094860800000000, 28341695365616831301188399586885160333244501733995047024309742390476800000000, 1047103458479554577281458384389092808039448465899405866038752591216640000000, 35221000103664599438935198027450288950182639499378546928825971769344000000, 1083140635604999065770438133225203083439226525084366101357860487168000000, 30570752719532052447623404309133216036997711983814554284260851712000000, 794686704690972011208527018224674082516560452515903343595356160000000, 19088165088909306368130598431826715433808650096956310916222156800000, 424926552106482795313527283875250579957010847862867983907946496000, 8791295262085406114754128790942811754248010957187765887827968000, 169474320541933843690473081685451696223595042387765693828300800, 3051499144588877297558597159990348031768454431224732477030400, 51434946084425190632458405080937660132876891438807756308480],
   [70446515355660279086933510144548669123339543406195582116930450647660185518080000000000000000, 352232576778301395434667550722743345616697717030977910584652253238300927590400000000000000000, 789749812894656081496232953293709981609091928539928819204564796138631410483200000000000000000, 1056312524104831678216256952747054683235026771262409915141331374486076994355200000000000000000, 947874906734616691651086785153579201199474421935149161098289225150748845670400000000000000000, 609906443283285018799340056244688499881329499289452841809324010672013753450496000000000000000, 294364367895621112391402029110827924864830969354871097950221946882957328588472320000000000000, 110239914585821526092512587415526069625688689467992393035413862296181868320522240000000000000, 32910390814242471364236971890238926525459351009183796245016117577035231564660736000000000000, 8006552708489950559031397204924360697318315424012624901594571512583674826588160000000000000, 1616758903175073857525803101617219310192127574707236800888572253676239000174592000000000000, 275199548304544074461599635892731936058652546501481625188295997012479769051136000000000000, 40010626985412542715351518562001143512365345171739405363244113830905712465674240000000000, 5025201546374873882825000181817629684497312962229749273236270121221025966325760000000000, 550630704757108046417279264403399910748624704731753497653056799002978617917440000000000, 53093797703127227774198287890549497298993117038607762860855108789534069882880000000000, 4539535561211506847990530435881067506413439955247324890717907321025300371865600000000, 346500004738629407755890605774335940213534484972974943040781563750693365350400000000, 23754648555781688566364822773852333294288455492767804570255739577921909555200000000, 1470660792033354388468051626208750774121944735072696890117770982516483686400000000, 82629135379820520806050199807158327707674342784682156336036344820263813120000000, 4232072191791028840048246608674755138124287115974187155328221545674833920000000, 198401136984843332997863665076864791397829826591482427618802433433534464000000, 8545344314095488824217085921092645165724419023216833131457124694491136000000, 339313663771988684805428641074844824941188912783950495792067064365056000000, 12460506701449939773562501743090360796976949941391408984620848203694080000, 424429844498340485886652451981068861998419125577793338073674568695808000, 13446010337256791329557712714188578482479602623121871980296020688896000, 397189236610087051434628048900018971743991205060185629766596552294400, 10965872823313054157956628191903664111460489175910662505583968256000, 283588790666424528358787363782480455588405391688543179153245143040],
   [2888307129582071442564273915926495434056921279654018866794148476554067606241280000000000000000, 17329842777492428655385643495558972604341527677924113200764890859324405637447680000000000000000, 47486498319428072221056723909090728081187808125335365306032929283818056392376320000000000000000, 79113840431282145865093865056716289632068321455300107332975678481150261256519680000000000000000, 90113305277972024237164034562813067019359209018236984582221735734068951415521280000000000000000, 74908836833013522378845793149506864045189987494734011743865808011844119205983027200000000000000, 47433111747152152538329821604269013600903867371153953789700914156971333738939023360000000000000, 23605153015204681584928540749734847485476927287287822740759509463257320089882460160000000000000, 9460799747640486977646770004015059039683474109317015295734270851642554230398517248000000000000, 3115398564623060484769844717693070668264215883707440779776772063366012596603846656000000000000, 857081880141483375102602093441885036254585256867424506428915692479951261241704448000000000000, 199815395430639628481584783490716068518868931013616289926388995407738466124745932800000000000, 39961971293858051825516114567871004744019189008062241600355487338077317839003320320000000000, 6929306843173270726857061095906594470153352590488682659984583956034697642104586240000000000, 1051465882962466760934650386340448422976276404648688080682942734718069712953016320000000000, 140773754635210726270427638794208969205042752400617081557271504260531852127764480000000000, 16750443519911650723512370830812829946253303111322984129284653857364135308479692800000000, 1782898636661559418236154483808984021228735649440734434728890527956004863842713600000000, 170746368183717423694664443539690003587038962590087423033324363869367656513536000000000, 14790469816972611935046357127522003256408375010124441971736408760439030153216000000000, 1164355974800418314242727451919608234694376547260089768849016102979157685698560000000, 83665263009811871999014048424054223771206014557141409387198662486068469694464000000, 5509100032005345258495565402895046879093737461004904097414643081255061553152000000, 333634271250444427564690076131306304183102386145459149697671551650805841920000000, 18645254671463333441535650565039224096066139435024266781854484281646120960000000, 964529978429866888820371982506893283699291449395691284872765082150539100160000, 46318669511970941815057876117765410452002331613640598859305886759637745664000, 2070351702100004159326754581572047504337902577363646159944771183694577664000, 86348599412732332355151900935953985167347256362999805022776302962422579200, 3368166147974467737457495674948685057197202809069303568171710519076454400, 123139689099603283637973307244966522944602129859387732815123651357573120],
   [100678134231146490283668976498009269415698398890797229071110318325598927988981760000000000000000, 704746939618025431985682835486064885909888792235580603497772228279192495922872320000000000000000, 2282103771007188652788283984989324286066470596904586796759518337636361527151820800000000000000000, 4553263309137544452192713315271843977447988852547422451163756310397871202332835840000000000000000, 6294484979436962957507624167158940834467558661196292359496773305456057091107061760000000000000000, 6432801108592359189453257757661390153487059405782947773580469230322473237752892620800000000000000, 5067833480840236211331123729999693279206056917685767001366298873731672455107397550080000000000000, 3171183980086812332091680573540822666567018846689930897590116893831117553599198003200000000000000, 1612758862469956473022088535850926984645731317799617674250466384356016897351183499264000000000000, 679056229490545657353571071896330054241921833050950660149096034022044483009103527936000000000000, 240397462834557527758876875485555335134919841506992355886629919381942664023827808256000000000000, 72501704081485635014182689368897774624116136545340058400154873250864121647123451084800000000000, 18840538044967078443354294842288188992866362943195022258555837559215697725281701724160000000000, 4260631386550160374533388854042974195181541804136526803400040680339468402276748492800000000000, 845833437214379793913642536167988023295641108701790285545940325865469840669288693760000000000, 148556064860582734395035554407510567593204570566947177289926367353250652889116835840000000000, 23242946697931227466520858094012932630127164155264515140279660112684214049841768038400000000, 3259700511997539353996297349165670248537252985322061679639574778556121505853341696000000000, 412073000559022930494003414575110622207871842554896244826130045258199553564422963200000000, 47192708133584728650534838980760485633205154329669606599003902891257366585540608000000000, 4918975070215985977481587026201185381856135373393013245987559915661879105426554880000000, 468590798930271668605670007852907253072838820853461313870133812255542865175773184000000, 40954332269214863191044949501619571932912151056210946327676571385273171528646656000000, 3295533100873057693663159136640752910363648206381368626303834039511999504711680000000, 244954088931385395045005195210835143545341455413329350288291214976067539304448000000, 16868801819841785857658536093777229295671286657639105730263831059263218442567680000, 1079286906320785706346098167693794564540594835640743379856287045438109281943552000, 64323608893166855756563409783098767411837746375285082965744161778925274398720000, 3579612655799771704408977199016758251626955924742395243541472482283876489625600, 186430165623818680652898487203013852768490112138570126188598727657298617958400, 9106066424923795225687021078653237332671816670620691817401936155730238504960],
   [3045513560492181331080986539064780399824876566446616179401087129349367571666698240000000000000000, 24364108483937450648647892312518243198599012531572929435208697034794940573333585920000000000000000, 91029680910459215218767125214881152738072688553002795409500210574883459071234539520000000000000000, 211624557330298346491492803918356184143211720396724447447726985268105135618596536320000000000000000, 344268263426905320265660495858621186648970255156869195166838900817772866548352942080000000000000000, 418069059353180606945980574470856929376681059896389131560532842368742524525153668300800000000000000, 395004332093399052080813172220753676812532147943325161670231497934513087935207325040640000000000000, 298987901622133916170539575216025777284281098654093593335178490292157299051139023503360000000000000, 185355484759263646891645657368934463890607932342680659495919018559356816791523664330752000000000000, 95784842983968583164805767826999597823907685611709338659597029944536080454811629125632000000000000, 41863330125340123498217692204524766629988176303510717036849317849670896929942492151808000000000000, 15666098395218852523136030588205333968369310268692698517689042369393426982248151357849600000000000, 5073325218699718114201855559254866873761030486484620797214911569624983581633119812321280000000000, 1435050561890551035479414303523350205869313042449431268979787779684781625383705211043840000000000, 357480382780061621619430380649889302589645800197235959497803935208238374109752621793280000000000, 78999460786806125828942604424846220374111656247799911852911873479607903296149593784320000000000, 15589355022341651110947014953865605856437795542612053833862714823633217881934797157171200000000, 2763287887571584957176629228554982471902289266800321771914148359300571153100875340185600000000, 442318862986577035163023125321398815603555418000795957896259528138970585001694016307200000000, 64248225628047809135326442973025277756158576643269549678560747778670953740238218854400000000, 8505946778808780355286442770380576663768281967875147687539394467345581172057796771840000000, 1030568020002319345977502002396580104367264674921407469794821864256839777221919899648000000, 114692797360304450667265460048595558166362644270782485592546834084744728142097154048000000, 11764864252381478083452653532070959823879256158353078680251422195274318444102680576000000, 1115839414054109969236292843604807831028732235958915619851276932360256763635695616000000, 98141399193433033869618391149628793948926399735535879573730484516132572865348239360000, 8026383633012889172870752965450851616276352010823181396014395796267361955066413056000, 611934277203358786060878498585401084865685105812246786378554135560840220019523584000, 43594694085325446652392152836512546818949691007636046854652424004104009454243020800, 2908485902891452642776167095642879831032139537982271252080666677704187464961228800, 182097968043580412276703080391146112548107384974205704287916893871441778814484480],
   [81213694946458168828826307708394143995330041771909764784028990115983135244445286400000000000000000, 730923254518123519459436769375547295957970375947187883056260911043848217200007577600000000000000000, 3094913229268668681805607265603941404735421808390553418216569330030152588970898227200000000000000000, 8215852356286282980870497597326935933196862552559477799244161084745057683754503372800000000000000000, 15378447953165036474389293774945701667641953625470830415315856302965840155319572889600000000000000000, 21650484981662041812698685823920726451239583522419349985911781544333140929912183455744000000000000000, 23889139425502195425458612056295006843646398266902126538244619228768746968521090866872320000000000000, 21263881052361560805538748095703368587037641828433245950568871246442405977389875236700160000000000000, 15602004520830196294563714844733695723968778089768245488998813398033955602538807045390336000000000000, 9598514657990456848774799561971937744919102952232211011761429238917080167339220982038528000000000000, 5020598840736373224633245506781352726515446913607757991043676071450603372374250208886784000000000000, 2259010373115805328841714860485358141444773564322716759846471594330786017361054814070374400000000000, 883204658005233019167758304586182610027468625817449965693143013739576767315031785042083840000000000, 302691645084786558677072845238159196345272822699058198796987687876936274292464658142986240000000000, 91644673330468366194490865828598750733306152327182783370850101186256589316644978861015040000000000, 24682448367488717612651278462624657417820539531081513173787345264881640842667167276072960000000000, 5950359081388201967562127122326301595177819626133450562405117469180676002780183065631129600000000, 1291249240190816694894256397195941705276413991356552374355312809729219724247317756877209600000000, 253513573501021224066579694248972632672664025755610061918363419138672066311217750632038400000000, 45241014694525918662760289408248802278600778162042514266967496640501977698581231330918400000000, 7369651435246088818362658057238150544761058333568232470769591173932789035769255186923520000000, 1100111600437366667492886930003543171606545754312656324361289062061242985385148266053632000000, 151028522796008633826958434805611194368471001098992119094619827450490610463607382605824000000, 19131600907001840873468853889311266568870246638536680554355881528473856531823209742336000000, 2243079597802438089296950559235632326538365909097592961482471633331421338060707594240000000, 244103712369912343165810450125295346488816342463516836956869933000344961241995594956800000, 24722349454304848168512401602737211698327269305003434246791245519415858260185792380928000, 2335944807711205123972043484451919673541155151352600897209829675826326027368591785984000, 206392836340978276745246056980973948225470804342796124897522460669529131665380501094400, 17089290008992568306987682759170600178028316577082628162410962389491212681917182771200, 1328712795787518262985066527874051526294494273872728878030769155279566447353806192640],
   [1932885939725704418126066123459780627088854994171452401859889964760398618817797816320000000000000000, 19328859397257044181260661234597806270888549941714524018598899647603986188177978163200000000000000000, 91469641714578610653052420488136075344913531613940385316361721954409414953503660441600000000000000000, 273005342177880771008112086589104973260914042221381693575031177524863300981579422105600000000000000000, 578020106554693654927323255962664506338010222516468854372463982387653463229670306611200000000000000000, 926017461272995436704751296632894514686341760118763967028998910268327083447608428986368000000000000000, 1169575812992638957037371135761234644550282892903795971200650784999134693853474447960309760000000000000, 1198415974473212069131628976819430611400351859370292706063304493590886708384883627545067520000000000000, 1017685085797353548416616699810806179654398561487549483244611667189987461710732198148046848000000000000, 728245720897198776810415805939479990970182846159453927410149308538158118474256313441320960000000000000, 445110316506468772281437996189321055948165079024169327041658106314674493740015033113378816000000000000, 235008086161891125118025889619388428242466117787112150565762872966963247827749173148516352000000000000, 108220869733978144510562529547958167540762418408570125276983192157948161684789155105939128320000000000, 43832348839611840090288842949841435599494405675829272823321742915195100284792571708288532480000000000, 15730612256771009249853505465142947678727898834021063078326065137239725817533057803925585920000000000, 5035300769641801991483032419647466811726703785924773424396510820045225225856221802072637440000000000, 1446122600298727391996883893144354541649083179729026992575955017645789687087259178322676940800000000, 374636108556999812649414736772612080304789504564387498672435728222965197304680045398405939200000000, 87973645198028666204637254386082227447372578405717944765735145297404794721144397150919065600000000, 18808928924653190843249758285976230986465713481236303464072842409391305956669701909328691200000000, 3676320380926694469674220234006123829504934595842638115323527479107228266742299307970396160000000, 659367941587332518762519046018140348904503227594702258707962439845340187293967800839700480000000, 108895248796514827944568194083153157607839517976878515030712533364257530198228327152484352000000, 16612912852129284424433516470011556422225827649415816216090785514179926040521550518550528000000, 2348156005363581738503950563114063504047442714699209037377010264314145141096411392114688000000, 308354705723991156495406090508150225318760699093914248186309520292734733112277348269424640000, 37716671677150103301459299608786852543763585936998561473103887749293917720028993283948544000, 4307430322999171747199156347821077995141888447855217051576509595853738260701457581867008000, 460342857508310456756854281619098163044377152748587268065241468420093871754190519481139200, 46135810324793597929954908848298706598778490522163983161896022782982569417676014223360000, 4344586293900556257229255391410243533239752558357005118833764669629462146961145300254720],
   [41469189252296931152522873194228020726633616238587524258084911971223097640090934968320000000000000000, 456161081775266242677751605136508227992969778624462766838934031683454074041000284651520000000000000000, 2385866130466303950383437037101776302711261224025979471439070319257750934501845977006080000000000000000, 7908687766640426346967921365782064240664640297949538525595315811341284795933501654302720000000000000000, 18688239747104543761617628598387374868067836262466241582434638530998682994342602546872320000000000000000, 33578463106837697916230098265165352377930652826028388423885063898298486262801175172402380800000000000000, 47794697945982459064112473346745827944803892530957805901719302067485338791291742515290439680000000000000, 55450455031869700562188024416879688773841345822715931105589799729661015316989555466599137280000000000000, 53556473476589961850003943419834491736735189463144770985659707215023635656653711437635518464000000000000, 43775384289114998865143812524722362642377739022504408778118699704612688017799057843156942848000000000000, 30683683012277362616220027765018434676517177417616429653769701285165717690883936791031709696000000000000, 18647338368372787521955684412844093496109828843849254565306640362100650723798558555362453094400000000000, 9917762390885768576610236654033703114874628321815196015224201758612861617594833859153504501760000000000, 4653818514342972817334686983131087312311458525335042784525912051884159643080821652784383262720000000000, 1940392787291698959340458496952199938944075405264569010992942089265013340463072636963662069760000000000, 723432011733881552138708094489470719123450435267690241713715295000660389123885807740869672960000000000, 242546878137768518108898501743227769835233189922303289992522700045151306820457918471130736230400000000, 73503773531770443633305877889819160242558433694673353724811170044157561298633882708287999180800000000, 20228538934167607830469415535203535684626347474102715662682951694538515818048662482991448064000000000, 5077051051798233150252428793549418296913214560796689669167397005797616414790420610873819136000000000, 1166675672312353215781011313511499291432498689143730205956586673819353170889344231232377978880000000, 246346353781360055154252787717310789215698742658029077554718220101923361219425053920316096512000000, 47956415154848653604237637703960053276261956489820964637348230185371617588346427117441908736000000, 8633625723445676876857370461803396111834876055390888724600353060115911789171720105387622400000000, 1441557980952959348483042545365518651477984179336662884711663278423283246120909866071490560000000, 223833152505512685628061111911815348451842106528244753300971083611125780286806998289597071360000, 32400663433049221843560489958746697666450637651250954180287805380289473683801500883020152832000, 4382625807414926380640733789153183613753158977132134877884907639752706053519764273770790912000, 555157294611229782018577172679820449047093514617662997543734680203094296572918999501347225600, 65991964036025559364063159303197764901885221416931397477441617593890972270180913607029555200, 7375620809896023914345890223265247355313953729767588139961184398477758016911171460645519360],
   [808649190419790157474196027287446404169355516652456723032655783438850403981773231882240000000000000000, 9703790285037481889690352327449356850032266199829480676391869401266204847781278782586880000000000000000, 55586672695785575391730167859995331562192705987212182614764448735599716746148663892377600000000000000000, 202616499512427421504243174669209405584313267826010836240392261706578516970383201596866560000000000000000, 528622293716220919020492007571367738507377859710779138472657007840072874210775137926512640000000000000000, 1052944318855771665061478891884041014872306113844569198482294559776875575060640635412493107200000000000000, 1668148434715683325195633412801349614015555381075070704924723437293476264960266669866080010240000000000000, 2162605765450764725643780828594026204650407478389147978523206652506479367862410142088272281600000000000000, 2342907955895121288467412791415675335156433211431877724391990618200996901969958401253469847552000000000000, 2155904599904518140435072540883169842373296783476118289828786608215561946076738465307996192768000000000000, 1707134382020367747677573075509405905942166709531832120632076018188400259317339941932942491648000000000000, 1175849863088455710401597827331908124851762328880751983384559067053255927258525144218494985830400000000000, 710954503507087583565437887450066829872158630063724771814844122265988290828211124415998334074880000000000, 380321419565212494242938684262816845825264124703357621555788417850348419637783185342045198745600000000000, 181245367448765470013948830856176071261185396303609864223285464387076411309027087448637366599680000000000, 77417514872483334935815943607810071259181144407038200625536698281244433364536395774855248609280000000000, 29801643961157098389997096612731057273155599492151532873278774500332131364783370102375963636531200000000, 10389925558609535717881331120847995383094815831367885309529075255016077526008205197146383712256000000000, 3295367640707807365097074609315111556395502603144708917931298069941216182254697581670611655065600000000, 954763007204588427404969008688981959575072971845279824984065026660459054790201335912895348736000000000, 253643406772604106490323951179381904021514966492040434398577419819641678745718687425224968765440000000, 62000697190942289575438311128541904210360800178389320190443926301549062515588953553490245844992000000, 13989771952029921372909291366786580420627226467903504267996737603279852169872957152232795537408000000, 2922546535791985798746329341111274132091456414108349381299321902893931904088240696044740935680000000, 566832388826799114273775821173604821863519686622102768386849657436347913419324215181761839104000000, 102332818549432100374190359283256888956932848783431921404327862574714871325072424598473812213760000, 17238266733476090453152839026893594884696212962545874982161446418275022127743628952718075232256000, 2715660202862714452593211031343300773738858705668949289445813664182926884833910327072690012160000, 400944845870137654146242606450444296644553256691202652887847594660702681161882631482555288780800, 55589159025018512097514102875698850340068504544365226043665788947537219040104292679322645299200, 7251203309031010833085801949936513228687434110330554740858664980232997416215149660426291118080],
   [14431277859799332041077959871591351212868498451028458441813549365985637978751645368975360000000000000000, 187606612177391316534013478330687565767290479863369959743576141757813293723771389796679680000000000000000, 1168109673852536878340717779448749548271535015369762170608132551929061905606867925052948480000000000000000, 4643673989562301644401728631288040191423219976968063918263622317214885610419518125354516480000000000000000, 13258283160739343912074551006312818108513187655328485559567786065596709492875422604585861120000000000000000, 28999100913466933537772329868892177345628053862577040770149739915271018985494088240608785203200000000000000, 50620054084678569270074855567291838027505276745815701210141980958765607945900227433804930744320000000000000, 72547416785893428836489393558585627512798799882040443006273854963860650650056097902418911559680000000000000, 87170308856950497188327291873994783234751815886306039433889829933934733932166500938980614209536000000000000, 89243513311067430639886069408685342255108438506133319061239804339505012284122911770615622926336000000000000, 78860004522216681115264249378902182269916732957386057771063888118798757371157835774449130930176000000000000, 60789219080856090197014337427559040121587443408655578978239379515934615760975364619034084297932800000000000, 41245404300319429350128169765417906721713328116436267377543833720199155514898090646527108228055040000000000, 24822385067308885526571955938335407529071161129219651446712886051989918043576687437832142947614720000000000, 13339626104106476045666403103585033457076525406615482729518733744608240560722151357444464354263040000000000, 6439478879656207893467210167418472599147104678150938991896685294891384551897663523558841898762240000000000, 2807145537776470061189284162619978086389971610926289501475132154267105333123767415391072531618201600000000, 1110349492579582555602280898336478725041074633150519739997619736782282289490335248253777561308364800000000, 400237593414825195313374759790856206930333476239412006807722316620414843004332210835966052112793600000000, 131995703818036047665514832940913891788069273186204070868533735518769946726287295938948395905843200000000, 39972875091733191572703881139682603396659184709143679288495675438830547218617584195946760026193920000000, 11153006793951261739522758854555835250983056286529848575202570837877397841193259365884638426824704000000, 2875999120229553555350680476984234364398755149066401997007636145149030778673595310656320085950464000000, 687398968342255912964680202213364333600586947979837782537708488162815436282050918502463499665408000000, 152693146683733262335869374049650984042600740583807326215142651980149383927122645663964125462528000000, 31601713085773269324396290008099027086680240300697963892390346878548061997872486280716854755328000000, 6108042911894942506850280896468969567314751988783183012279888724279452616282923473403837444784128000, 1104969792501603504723380291112956486365330516681314429858852641827018488164931804301630208212992000, 187479715590965029974627719489116306708709229230766967491820465288362790337782617723880388060774400, 29892315991908957172902645679495001389292363727977997330398209904892565685580144882523950179942400, 4487078431685599291704546240810393831455604726689900023661597923589667735454664088616485456445440],
   [237085279125274740674852197890429341354268188838324674401222596726906909650919888204595200000000000000000, 3319193907753846369447930770466010778959754643736545441617116354176696735112878434864332800000000000000000, 22319618875762085035500258881716324450642759572842596906622183987928338675483450262788505600000000000000000, 96102714945936825678486282517762170357737637952596005988518677712269117893110760212948582400000000000000000, 298053739548590799359052247085818385241357215331436177634906026561669115921710950829051084800000000000000000, 710214891260941895888724997641532511001080625097794390724812966432147265782365359204605100032000000000000000, 1354514057462366440200816912389512358707830493461322134576383709905568658399921080560787400949760000000000000, 2127062516746345259624957650586884836684057225747516035297981189412724570646929562067269666734080000000000000, 2808284304527215961878583791017663877453059328667190537581352365771099712318143088991330262581248000000000000, 3167720347162047865951481113820795786864762074989906378908324499533512820691861072834129070915584000000000000, 3092198633498072678736253522277477793541576418547619991634042463621829875798379793066567602798592000000000000, 2639813232202051063066361505846833130493294616939492575710444206951486252348397999801399239717683200000000000, 1988391340394037890042135879099897512647539328056878651533167730368917402794646201353083286580101120000000000, 1331488904684221478760771704567441047684024966326332605938140027339336386651566724646880005974917120000000000, 797876994558046641892700428274173411821661915674831315499214892712120021562699065144442924795166720000000000, 430341704580849708746094676734874343379619626511604915116324522659940912713525894210274464765050880000000000, 209996656567827130083504801195401311920694980988620303832952778504962032728825995861887285380041932800000000, 93142895940296048239229610021344968268144447903851509449381571705582024765195959644782192078146764800000000, 37709784651306288318485766877540556865421014137211500307161249427857776222471763588067281163465523200000000, 13989237964816821968139624233251237381164344740136838051058014848668284870849371836882549986243379200000000, 4772007891736646219153066072219144389003470662999552880644851862282728029416508658697954588476047360000000, 1501714503576717183273083250693662527119353000684491193025898720893350635257082795229840734993514496000000, 437280363732512966638107043943576557347368413003247850522851648400033034559990354858123281544773632000000, 118149917445314081050144321623832981939993282726788835809636650961267233110977613253443634130321408000000, 29698835102232676472998798473534733886536734260913846130407434273272209997586680235926575120384000000000, 6962021251593387355905528543863241901589439278711178362713704814169533740310972640252534814513561600000, 1525497589427856948560983042208820796664540866292146061420571242779877429835439086206452845200277504000, 313110359154263820263725497786998824704481247457854515067997203881877413852880658733274308062216192000, 60320808419126233579552898833999466064537675964856513126529060067000130552758397920807652728976179200, 10928086452498634931964050512103528088015269931274048828388875786426631418827820129944269974247833600, 1865113955129141746357264281331321054837613824910047625370741448695873844391292184025520823357931520],
   [3603696242704176058257753407934525988584876470342535050898583470248985026693982300709847040000000000000000, 54055443640562640873866301119017889828773147055138025763478752053734775400409734510647705600000000000000000, 390412249443354979067353265365505192483796607372640583712999097018017501858471094329855180800000000000000000, 1810017918280265803591659209232626371779682820607641185948540164185982174283492271646887116800000000000000000, 6059564343297214301722713040874013985930986405378103814525333013404924238812924692223596953600000000000000000, 15625264013184742643652726801211442338408587783928723305521718027632334474095123108748375097344000000000000000, 32329466664715143050238962652663801061807040007438588382199362901224711927359844766812932333895680000000000000, 55213867369994024646158806376051051406648019964205637887482235015052602752243413534554220092456960000000000000, 79472976201520373959722793565449566972118854454113029536400507362857016869842283113142089221668864000000000000, 97964597391161517547039910160961063076198108285124361240480126149897167824928944304449452213534720000000000000, 104745917258931010126255015298600867306368210739622484572278570274920150513899362852342577514938368000000000000, 98165481687325763689881869815920536919097427652121971042557105728615843654784472738584740661035008000000000000, 81345337517955337113616511143887439524054962565192585926000712163982955709333720091774403011684597760000000000, 60048271033964105255640346940475309779579908871871688086361641545625392738451051462015451957076951040000000000, 39744167862479316899662049707571763476997453278777442643715442629717893894339810362320989299733954560000000000, 23720394245184685973580745062341392842821487898371223041189335029416819758796081277480387411150110720000000000, 12830455776217689100268610922903780393877708882021537037655935091973525255339674271150065562591585894400000000, 6318369670620192452212697049126992592603849753881659531237056890813661027658678167579089058641058201600000000, 2844424639725834674860598394585582907075265193875926422675250661981795786713844718369841381404101836800000000, 1174994091899721973458477183471976249664684222198005364451926443090877170127236813195046214172252569600000000, 446908649061326058582194486569502693956017917703845340263094375847710819876899129257178615126037626880000000, 157006070599451417768873662546884122742307990043103446997090260277600107447688896942478620917707571200000000, 51097430777380886916808082142629306139907557922842674443659998012416774363313122747429534568898625536000000, 15447085941105836664503695995652737514889600349253674878256353708456266789183797803864479696781574144000000, 4348690747442652357838786367600101189009065107304104796412754853968270470368887404695763947224039424000000, 1142779877649739381128128426837591872989141367165277031051915543036761641359691514038214959945608069120000, 280945174326366437331477966328948517070349784147893285009403798743170455570934110815553742608051208192000, 64749983316164119545853111820806723583454979053018855793617751595268726472159112342291424206634614784000, 14017405278006018584708099880138257073574322065260941785566372140401680892366066462105390325092161945600, 2855666877421167195304369514563977515219899351518016819025902837492700853406115181959212496339337216000, 548424445367989988131169283470965503162381928852097264922237368536503999401210449199948300293200936960],
   [50902209428196486822890766887075179588761380143588307593942491517266913502052499997526589440000000000000000, 814435350851143789166252270193202873420182082297412921503079864276270616032839999960425431040000000000000000, 6287825681177531380137876778932562341641641981831601334911573282857349126143304094182654607360000000000000000, 31229284826862580920016189412097721379054890903701674123916871646107076604975775606531518627840000000000000000, 112246185470750256123812638175269119639305527810804667073218760900737272913990604167774145085440000000000000000, 311429285531373367487008722160038381846747207426605476789907194765611379710709391823420723403161600000000000000, 694832889665803651976980238190327504889647428608916442373234233985376340114560793990041886460477440000000000000, 1282388095696595598979245697744796329157687196825675736041296183453279179742386767587812794056048640000000000000, 1998972720700878723401303415616153026598374456918707309209900248493469471234292775778499591879524352000000000000, 2674122143318545385020901184074426045877484594342248458797510491447943786613112710087538862807056384000000000000, 3109281254064189910107304785026973541633571594272056145357540243278147194367693780040379126262005760000000000000, 3175061585513680167289845856144278100826314823443740963086499827543513483580651607272770080611709747200000000000, 2872275809462651093578795373904421272053640306382891263398283029182965080185001516323172416375939399680000000000, 2318948141252452010850999966601761800548250309984447998712078422104966503020969244386833873798074204160000000000, 1681601410810612281085263104488424406216528902109741277769033110379467708975670669217744372629168455680000000000, 1101428884760605964221843321806384913622200345946789704821304660065651114830628142146963264078505574400000000000, 654862692518484826181761064030627111017336034621174053664379387753443883566605630831248914029883896627200000000, 355008081332013977730133185039080465801271662374897635079025433855187258889876379362862087983272978022400000000, 176184289376543163596498845283849900660248450045104620145257701300524896951109089409497993176311398400000000000, 80338976158094945360138069486377472964924106017535605285488135123348253418209409406292804582235963392000000000, 33773066746579921427511298998671504089030501340997964848780670936384074495635162457353586780504997232640000000, 13129219377333974943899497228045441587984188827810199581893946004620557371733391211117061920629714845696000000, 4733362253508615574310554466884954417775602992984100401074925920006618971698323942681034058571288936448000000, 1586764820378080635333733899524484684795081577614745670896212757366373542713171651088576428656579051520000000, 495836306861410598100078083013759456252438129298253605451355540042245432461259828242951790703170027520000000, 144759750909597324471477610787092738314051084222019445704690284824575024526636639627525910950111147458560000, 39571165793302615350862808631602509298779115088985089185154537949265209148654892096187824126109685907456000, 10148741866123219906534939583491931337715639576554579293334840637747927578235064284630872505097184608256000, 2446679235329978705416767205968045265147393907096519881509371167532008041273601925224328285577439661260800, 555463223015917604082334244421046596929436949753344066296302821741151872736500766649961934396327565721600, 118955859236652742708196233285989213073078160811439987550880095157879195436205417384007979609251045703680],
   [670711465406824296960443046041461189875444067774340053002536358815752272027044705849762119680000000000000000, 11402094911916013048327531782704840227882549152163780901043118099867788624459759999445956034560000000000000000, 93708161923719201725920167702347850298050477776149183586328775722338617139999011806470209536000000000000000000, 496382670422758381698614085410714937471022462969712770508031754916794571308802749459694585118720000000000000000, 1906505001553758481001918426050675533572537809205930234492531301586621402023274491592618310369280000000000000000, 5663350602905104628721722605168077465999520179134316520480838674380159148009965247171980947777126400000000000000, 13554257868435129511762552815349908531900166471404161680853301537020363167829341589087641899494277120000000000000, 26885860101940440849534279248280538626890799083875200439954825073059664817563759689951076346652262400000000000000, 45127178745625464736241812000444557565463244783028691157225331979904028860041374661232671797580660736000000000000, 65124365514155010472813769273832993905187527367138743627874839997000342304419097627064148807578025984000000000000, 81835188413910784087928872027712441938238270006286232987176104696738998930642863194202040860476964864000000000000, 90472473392826369369258246399055639553595788865725176142327625368445880259182752570809975329682305843200000000000, 88760109332623261455457163121275446483734109546697114458014366912012379883020285694124979961429061795840000000000, 77844439799856950447205228716188003009124383151391777818724737902411143703148978340812523105621010022400000000000, 61417826412749697051634769129720242148895402902739875628378726075657212378272150397960904931899856650240000000000, 43835266121867200623680736737525642800588920391722798207472899604680321194922894230356000164526895923200000000000, 28440966003786754223812132245489650722200502088662717777442712187268883424679667073279919138926495373721600000000, 16848450997519518279897314219862996950008543464828055298225267169566870326150660628609542510840362565632000000000, 9149278999100028081100353318720549219311869604660993538865124856800731031562736511297394709385502837964800000000, 4570714575778148483382380029325842570036648681148589360160546793323360235880940115085744965603624484864000000000, 2107545895700165535396082928880604577252521507138837162222772382583656018902361299448972086077858271723520000000, 899655186087002693521893338773194921567288512436696243695171981544375453747884526531204337135472917610496000000, 356526482269849210398713426119000871573434461356676834258183318229056158595370932837975258202715291910144000000, 131506495443518655027597500802103257352904092916241677680615376985124509597171800196704752545022145986560000000, 45257237263795784298733369426259051201493482683627042983140757109142669764413508972142568786173406216192000000, 14564352696024599236739735435667921908011096489941024511930857448272213854167975731728706943552720365158400000, 4392096383042541183232912730965054062105688594752659426847843867667721895103037456768297394691407114928128000, 1243625675343252328333207097779185180755763044846337347733242968715736788739107489078703681936038371000320000, 331248470715306466560527843921384625279062691513604959692461291546086148181259917330229522730257685571174400, 83143413171584072090167103473412969332372561459915782093440739382228689537610607337462024197277660846489600, 19698494552740165597997662936670097799086393293040511288923679990398342310678649607153717984053604636426240],
   [8272108073350832995845464234511354675130476835883527320364615092060944688333551372147066142720000000000000000, 148897945320314993925218356221204384152348583045903491766563071657097004390003924698647190568960000000000000000, 1297874216295974002167060790054120104383069932533977680201459215152806172123892477491357794959360000000000000000, 7303945755222590620646669113395002109058512995816025351152806913097213335204496981630578023464960000000000000000, 29854072154904186225449457887708276782163973553588987451577044727677650418962780403790457853706240000000000000000, 94537518120279680629836678521187815659351904681691647364346782049115487695880707939147924111779430400000000000000, 241607536740121456414396557152950347310557483467864410981975124880958555181631046912257402685945282560000000000000, 512621600397915623438329284175845563464002503880735597987710991016089674124034531116780077545936650240000000000000, 921883326405961979524179444784297559030340309693719324696151888553729709513054579009968008037713051648000000000000, 1427782403039655529702865237322808867130942638955950633229366813311385341567497273390516961848462409728000000000000, 1928598514364385058044039527524914653386544204008313442486021349237473803399035843495176624516586536960000000000000, 2295555806301441108774413733417049015404150647448297411630812830100790119444612313790171912335100634726400000000000, 2428437506450901365791226106872270378608786905281489748053900790170460642126958321350415727228237874462720000000000, 2299969639847828527225056156637505760668943848615821359080744161402463016820405382018858082504195975413760000000000, 1962456384670609759222703135517239057146980385548568131739104983813709233622678605778071893303584589086720000000000, 1516849938301749719388384282411766824994986282947215305440812698611470430053039094392888398166295052288000000000000, 1067222020286345739762571047910484402203182242092206768130338823524577550719568936417380102498000965520588800000000, 686459736335894987990115280654522027627337466198236146769002755382057928668288310782074748260221544982118400000000, 405242192449939507053643166776094370189314052265469295696696865178620923346841687203106775623334653381836800000000, 220337022239013655496657061616136470711967941940344950150514339707031522393232189393393409448202374584729600000000, 110696530701687471215588920342418181686707652716122687929121714843837771439602804539742293242913536459407360000000, 51539505120391635248024762036745592207457953110134239768995053654226405184648790694904785778725576341716992000000, 22299388956749529492365675039410026119883792411103264620711500331629103088571763368691974595600387409969152000000, 8988603611791395711730077075232987504791088095307732649621501294701652162733190862824370192002002991448064000000, 3383464873248275575168199044987172012589506750042031567672908304612829589190686703292308853238857438593024000000, 1191947299492764050602260326595150830499933412191445493869039660156212162814082049984486465904730980661329920000, 393797966600961014754381445276780450079514214149910741616631524988701807669015605545957320369630648230477824000, 122250727404993966740070996242183772253481816734706354972161253571163846990704049485840070533228536273043456000, 35725819481122822577789318311484506740881810771967757868800772459039493752693340203490097224008875270943539200, 9844917431671079843753230611543224360330551138229530223538154776668135404181002782555932334347438381019955200, 2562397705373754955836942967432767179221610502741736981900200365525241109501997999647373289663502448559390720],
   [95782304007220171530842217452236738343616047573388211077906069487021464812283226414334450073600000000000000000, 1819863776137183259086002131592498028528704903894376010480215320253407831433381301872354551398400000000000000000, 16769256567122352038940110192882841085714306407735382096570645500209059171141058807213566250188800000000000000000, 99913785282583225513218827876895127436355806349831849686493728729686822654401678469877862708019200000000000000000, 433029300589397425450574085494896984256619308768712135765550679817964936274512322467127311623782400000000000000000, 1456210328559074131585804859792326735377982135793375399911328542569826117249489820690343431289962496000000000000000, 3958182155598822771603333946353761196697112008282946518133153082940147927168887585284314146396627271680000000000000, 8945469550216119575017244808029289145875524381263728607809398243895109470173056186684328267243103191040000000000000, 17161396593947465926982501385310192392310060929649384647236182205123170018245484566159471944569574129664000000000000, 28395542488968766400450358099351699869531936621555117911496865631209163176816527959309397129985106378752000000000000, 41036640415682501341573524754142140413851934345327541509683444232672369004984677055097506768006882000896000000000000, 52333188181724104092438779468285038061584082555455811712327760061622968652959491522523210841674544159129600000000000, 59398908130488510039009998681081459886584591205556427384172146324618973353668861086933901055444016861020160000000000, 60439693707834935332877466791390228904955435584237997456745851984792810650550789252714743308966938867138560000000000, 55477565205050299555994881136411814651507363923739124083168504802426748246123515397617873496967721475112960000000000, 46187754165759823458827383014807540810726331694144252921297169193669208740863478525085940336008006090096640000000000, 35045768987845395066406909189739477477318992674583413032457769941085364724637142816275837775537034148341350400000000, 24338942409412644122762830897470209596150036418065365288449245670473174106776117755028082322450444664071782400000000, 15530857726439372895256174398693484081558903342026528579117872869819900154967847224213682471033320572033433600000000, 9137548527615926148391225966047758586604741713644264282977256749146861120110157384263471523343163603917209600000000, 4972604907970390886326635683671758004942102275502033375216410587631100279797372586277160256615935608598036480000000, 2510287340530508573982493775298408243373282061140052727168414949208296310316991558471541457054078002201100288000000, 1178730570166190267169956246085253214226505263552383029243682652781903932590731264145927024357620344397234176000000, 516104306904448694995398101333658289370731329195790679558579435108378383022066633707852636295491368070938624000000, 211201315491635672963529777728988089933667426026307015437213667304077470143543961474680278863332111118499840000000, 80952292052493046880698519514263319751368770335120728315362713332562749575383521789841629498188278933120614400000, 29121406655242242929912040044368384820114130757051478906585675576545032372323865620791284192682360124076982272000, 9850759390948975436286693556562564350164215427059729195914256556178093252208099859603415775238825104948330496000, 3138890736598176832731995482873445228109747209429173593912132952693793926128048416815085536684633342382545305600, 943762572525966158150380141888452444666409891740331004608423221678119607244599364559808522325551228230880460800, 268176177863968141923302696668535307016052041961020061150908551218239094420668429881684136358237520444899983360],
   [1044027113678699869686180170229380447945414918549931500749176157408533966453887167916245505802240000000000000000, 20880542273573997393723603404587608958908298370998630014983523148170679329077743358324910116044800000000000000000, 202804322003571069174472951177628469691443984571864646641591935458807346082026743562943123056230400000000000000000, 1275375484065874937922501879341976668291534507850304773286141456750995456413152733874099103098470400000000000000000, 5842124410033150430525267109368034710644206317509612757673649255263459308819460879787617975848140800000000000000000, 20792709437749817816355301054566363681306140196772568166200485795461108422623999882283243177301245952000000000000000, 59897383378235254718208374264933236059949296623665954149850434015163654655719503122856241231131039498240000000000000, 143657736728329949798088326739938158889003424356373749733910734005970454835513234157052148253731145646080000000000000, 292870834427643069509946607372994005746333958900382590458745230813063694125316410265989491315050285105152000000000000, 515642001271490243628916599734656766279542317527541382101412105713693276731687958239519882514061464698880000000000000, 793986060078050537292383121099803110648082123725401513936031400368901350687043527988619873823585745240064000000000000, 1080237380662951181910709342343132084694758766222710072492307872719131975858067232144477422379353547735040000000000000, 1309686667181021196291146631164044625380216206467913879978727313019206081627821621957515629007009008509255680000000000, 1425249089999334023718696686065223081485943387862738113314829014775998190973986514922947333787950837053521920000000000, 1400823856069829289663132481055769003088987804978963742157972726318441509701690843811649540288173175818158080000000000, 1250238976263104336582486740411612111392633769486250372566369446923722750678121650035367271004653070172815360000000000, 1018093899692573445026491275676083914185161688140294187114498956874925242563465057388503205763396119265751859200000000, 759641970978740959723724985690794319812781091776724205866442082919158564813174043442386803523530471366249676800000000, 521325759680025418350143235657725661579476365374762842786772764917341184616092168922459612010844581842544230400000000, 330205054297745889546156730045388557545873686760098430444267105986166295077719789863367026493229642438986956800000000, 193639636025249309635838958958098484327093195529377898363339082318602642660404248072131280833608673488892067840000000, 105435857168176822191208402025728429811937678017511635814471555556924916029771196039319672614877483989918023680000000, 53445957519031841125863526038125135112308658672504871596268495072218335892130021303076190234851483520438632448000000, 25283481456685205175990873572287504128126974091871133129966174621567922381550583085690243779051901375177818112000000, 11187730388009380216162829100992339068287780166383363279808806377955675898654988819180731358353094513264689152000000, 4640354312609759770344845101779624169777795034234304111526236132686031295093962298742771625261516570332453928960000, 1807697992773709178201261092729096339025103192278566308947882927367209609838738238042995005177201557908599341056000, 662635271732763222362665670994044861192835896374315344425397172588248419856283531343893812432478899716260626432000, 228958937508210772110160461861817811431948394285655393481350460382585453093337195745396193579063571079758662860800, 74695094217113948406334968196871386997234859824282158349551561944944486632392270433751630697771330411467636736000, 23043877728482331099710535242769814246843048772800428611249429047154931402299495169823376806132095473782389473280],
   [10738564597838055802486424608073627464581410590799295436277240476202063654954268012852810916823040000000000000000, 225509856554599171852214916769546176756209622406785204161822050000243336754039628269909029253283840000000000000000, 2302597688875405323617005459219755942587518329574793019660179081400122416817329826448854595938549760000000000000000, 15241496991331370581044920119467881767477267452111433854425228828614434112063762776202926378492887040000000000000000, 73577154209217356889739128728088051070817056227195247902868092524503651705911946157027029500863447040000000000000000, 276312543169754452903527104893422719721887949766221639767986104607524179734703635109285644234846214553600000000000000, 840908213458900464135551707202067684618199507811948988377074221191018799243780025032977945052964422942720000000000000, 2133302643693818079082535357786804361892280563819019907893781352369629377110184529382737027487270824837120000000000000, 4605849452248676985526014155141901058770848449589134513045908444429033955646652497044029640243644450471936000000000000, 8598326224142567724549457776633097193955368608772154324448204424491269461711580329104482050560016171139072000000000000, 14054819663228698042488338526248415436512018193565793059597392961540541207203782418382386991668396669534208000000000000, 20322848567281920249931870519525932632430416593616981204870655485971797344366914006938377233362928266746265600000000000, 26216947692606922844219953317948791929757152507904762659895927766492516215722949885098719086034959387055882240000000000, 30390661934479893091973022751030300612892454909123904509769576993020391472529059392159067588679326736297492480000000000, 31852301954235213023554000990015562173875053910742080137271625719138261692128281850009319474355806732015370240000000000, 30347191491613172207142858664206689601323759105297505995125265415205220390278194523484730217147608368393748480000000000, 26407545939001400634205599772586859811182460707294169623406525492987316274997239345775189498239344774080993689600000000, 21076387613662058422257515873134714297538837321662265182120150082898998186462421362954976148182974559155335987200000000, 15486775429972573805007984641378157198704977189604982798689408975169295822955046208556182549032980066372419584000000000, 10512420361628208925286128190331752155303915719528202302611078817909732002955885429762717796217311411178569728000000000, 6612534073244410355725724238286552342854098609611197723053623272191156287091592872784376720842766786027554078720000000, 3865351598841242765226388872878501458722421860407532560163831182947209731498691107709493717647045806681298567168000000, 2105231416435513866270940947789670889143130242837387185736154585257665604920609529789544735958094399206498238464000000, 1070899258408578863985587622029852632589664361353808570098535761469340835624806746428093353648853952913284792320000000, 509927428996074722241851863866827112941271816187249109463940955266696093051537887633484362500479289833637806080000000, 227764376053764755838412369907837950822612093927634245543643462982869077542509612051005206458191772351440355328000000, 95615565271361751976349398780592123704609271682532312893382041577741476852912931081127448014907130487113701654528000, 37794770785935583935984844190255462352589742112739912826537007452753653788776081804337705146642608096469789442048000, 14091027117166027434768251937147566799290170869161108893382700645307065182818290689487462179597003309176643282534400, 4963248244109647494850278302172310921714337579787231289773420824714439555470915676301939351014735300967669746892800, 1654121419907770676903326320137882886596603273426683730955204935880732829700561345275035131279654283550879949783040],
   [104456946542606542806004312096716194428200993928684055607424066450329164643646061579568251645460480000000000000000, 2298052823937343941732094866127756277420421866431049223363329461907241622160213354750501536200130560000000000000000, 24609069610667620163430307227824791632218690853119897195071874552707469339668426476068362907339980800000000000000000, 171029012704334295492023081261613049426986532362050422777449679795801763631391696618728052212073758720000000000000000, 867829591313640596382589410254171996351245384080867590309120004906544065221008164681672556941284474880000000000000000, 3429464020987075436328958164702258558254510038130527862096993213340348931772006131202023134717853197926400000000000000, 10994933247306827505028365516543082171751102667676563821662646244852620423437613014676824010992100164239360000000000000, 29416903333374518357228659967493642098875376307179702841028755344841494538428438771683903819905252930355200000000000000, 67055353685290583375616612691439456905387029242518841631077306064460093306885640796035042927378414853685248000000000000, 132309479837659039894366388525675119768063827677580650699643850179479772054032079600571346562516708325588992000000000000, 228835715313744874364439632302208229346019574753617006355730852183964875457868326132113919855789316413325312000000000000, 350481941429747346159561013835227248459458142441405968789167471489483846657913949358786591346053440134027673600000000000, 479400584202218428432776405644612317069060036268153536410090739291715417155685051568841953090582722299161477120000000000, 589841829454976614599144089341587702479880780772859495354972124693611689461249879373060196805547630220279808000000000000, 656823534080145245095448795672061289079105727767191935873820292240377231060139090192773502572035713605639864320000000000, 665520542248506340741665431315797479370393870258635873150719460359339938273387682460707129058788791453734666240000000000, 616477384249864197846228209657640129755709028233268566060229312585524977762788482145144794505282163909401038028800000000, 524240327966258871348330149542873635221366258667296104363249250060572523370664344394730477848914202710610280448000000000, 410796680248621110299982043059363377755439430685405312652081663833530915346456773163517133983198917943726859878400000000, 297628210935724373086678482017476096968045565984772576700884742212007226706888744766397824375578581256519024640000000000, 199988763521929367349773593757650266972096490991430476006819420456520299472667103277842281191655210794381748469760000000, 124980086232728990509710990053585516796657748062077997011919535690124927625611495784578786629598242616744815362048000000, 72828382939738055067352292208412280481023669224356705593528943988002910394081657991941234197878101940077636616192000000, 39666185498917092425608516300373031695025723676959078304920790197933867374454525907968026926052670536635216035840000000, 20237668200205733007621087653783706996133739405115220001332117108088004637590272900886842992862479745975284924416000000, 9692035189591149006687078354631469782877470304623077186271496205880720473431080598998961756041243821037577337569280000, 4365354180592558217053855379423489474089918028584128826352623429407003682091340577224673001028053175700705964457984000, 1852495075738032553305994121946123187778262637868830445862596548803822434608418174156156315427309020344191245352960000, 741931305325665889243854163720656497704498464601675504928314503831871818713999474197290077818142920316639352402739200, 280887783985239932246200587909216490709456860848281208232240153903142293877713607180372318571996364242174224420044800, 100674486138742738228475473540687639772594220011098681311229186868157205803779038720311559532493549754683097633259520],
   [962820550740547264124909311500166661686026552733957382120604438585642734976215871950803015166853120000000000000000, 22144872667032587074872914164503833218778610712881019788773902087469782904452965054868469348837621760000000000000000, 248170787585465587041833662083701422272650848008723711924192568078672193061123484364894086619946024960000000000000000, 1806788148811278403057440628180746149191016801923418234634068760713602516950869684060021985080676188160000000000000000, 9613800565826663650540758006299408935574964830347000753467015289695418636117827673533706704562201559040000000000000000, 39879692513425816994810141824166852605134398218151404504728139938076563621416520348474363367859255928422400000000000000, 134345797454266226853412175328534608896930427775385336819193956190602572610252195175966412562052991449825280000000000000, 378071260107134155941314299077539271025057663982603516407034546044851397626093260596569687091598261873541120000000000000, 907385446741858388775329858900330373504829083313659622343647840757508104839821651517394824605925358451032064000000000000, 1886963143612225682855401701893381339705899168980324572241636727513821432606982104096981340054683727423340544000000000000, 3443006356542408666342868282966747106174798891652846179626835852984675638085035888277721122088054378052190208000000000000, 5568557121451743910801091087467306506906041541457221927979801759235452891943779351066741236496181814073963315200000000000, 8051061186692691655549135145985582620767610689888353307454334176606663934261961379985889938180124916036099112960000000000, 10480316561673912442854851913852428382471357084492163173722286201099930914576813800070248640115534921176532910080000000000, 12358619910758670267804377886928423408635988525385934810281425867496909552057415340497586100241548030132575272960000000000, 13272542254704894208610343472134024690342787052074103526381424442074347384765089401024890361464350336608024657920000000000, 13042484252695137464059537565992601676901907043595544136015508411241730692601470820622083845719351258143091222118400000000, 11775869399620068247811125827897249698714267352635747937280656641917564863469725841129126130043626683379574059827200000000, 9805439580385465921865788083018568507375005832041948188178159452908691350624026937336931544226466808425987073638400000000, 7555080546822704585139264743606217729275885576150378093324884847512326467087419855564732545724321369825045433548800000000, 5402958281427632802045673504869961531605650545334638904520877411045033364442102155246240268053189788457592611143680000000, 3596274044411785732746688129824916794731474639000916935167368300147914049056200968268924350440931974299574826172416000000, 2233635171230765265108407496859558922500352202452576613031221544800878126769781838705584906556945399881385153396736000000, 1297579843079445362735427516908696901942549955025655500216163663564690777084905503567784931809395040980720064397312000000, 706590127373241213607801197908906584042957583009126936225839972152681283539262504984357323032259887250745476513792000000, 361406479215831184193990918870374274977837880259640731006566895777898140680007130202520502440078277374024857828720640000, 173957824899436148323657177364020389940423609879888093856275971209593230502350996378245461596627593585223023053504512000, 78937659572359179932439869575736561169244081416222823856359766886564673459068062252278191484400647447804530684592128000, 33825366908965561121002790037268428758708800086575059028277030144838894838052897366998322563765519179684640871520665600, 13708890379481004260530203396214406594645836612432822051121546495428364795357128708780036328765918805782461582776729600, 5262703132931791278698197709991141745628640335433174043943051064801396514720886197740561525265483073783975930662748160],
   [8424679818979788561092956475626458289752732336422127093555288837624373931041888879569526382709964800000000000000000, 202192315655514925466230955415034998954065576074131050245326932102984974345005333109668633185039155200000000000000000, 2366605332456086115791750513578342723978098258536974851887232161977064286329530926515924592358745702400000000000000000, 18012275021266099536897201053526267483376004565330113788434094080887438344449538966368240512190224793600000000000000000, 100287378035601821004268225310733655411152421554875817042008250617432706224786523435257934811277505331200000000000000000, 435709277596961520650220082569798575676953949829003432586869254200181263591600867407307997793683492569088000000000000000, 1538743865241026863025663171276640931194331605381543529726928649992781325455975735595583463139741928773386240000000000000, 4543756192398360629239568291374171740269005986019186066123939998520102112059922010447102946425593476436459520000000000000, 11453326982934558597027699651564455669240168520930068142215383440730679450105201317468013012773171130586365952000000000000, 25037891793993574545479576922963590100174573225487327014152356502909980551694917330635803274879584532541997056000000000000, 48068256601130666729317060942197194173959969912263491961229810825824022609751851208149170404344392545518747648000000000000, 81872117012204791055623142689202730922277131946906193547490514805229591769723574343970106350983926805282213068800000000000, 124767057874930146619446377078177992739152334375966808230957163660126590085254285397015979964274716584184779898880000000000, 171336027939207670708454671580720691738978129937870778941337086438001272537429953323089814447553051722746460897280000000000, 213323385309361735095872409632137609520992737779345841485405742612506085394686384903542088210060390292310489825280000000000, 242089314776709272121419676982087945661761874041215636944112022726765013503748131085741758562180199588023941201920000000000, 251585294670542763934915906065464959650939047764289213717519629357431538732738112547521355184995353371176271557427200000000, 240415756040786562416323263248770404396550308770126796562403581054580585040968643985980726354552464521910677615411200000000, 212038363752815462844227560930576552853060208995681462023196208422489170865001400964201442233180710609968475983052800000000, 173175673122024435096213005894149253931077492532685323575278416037111085449641515940198946397579769504850273684684800000000, 131369080728600016183551732258662990481844465852950606111807935213671334402996426548162639223010123834961060052336640000000, 92817890042408677892149778876639952751772454953529593423069845454362054047670576799431757474201279265212284444606464000000, 61235366805950663329028629817176159127148555304796331296959742666733775178836113327369978676470327431424820975239168000000, 37811103727010903421171913829838314029063088990083620956469280230137824346636111348748607126920396521860820235190272000000, 21898899041546270723695241621508919476188806941418559920914010118080261710149582862313091579875616714659843843031040000000, 11920232912829793139991442406775730825924442183536759792935384104907603092888512368435887090588686095079292660613120000000, 6109729974884224436753411890058042339947362572167428655023111444522023295206053009038541928143615185057289739956125696000, 2953910779788548211423162402206411843863003459899164066718983687419125769760878179988013855064962879569514129415733248000, 1349358839156532570244596939347093250761244118107898428524179169598560404107208567081731526600041121223043206129437900800, 583293205581794019886681151214114095104545316505817809219407159850911140881345398907775683897905803280634170208314982400, 238952943550916280357262691288234438530964376254587637282818910181867152468833682211418632565814113643007974308294164480],
   [70093336093911840828293397877212132970742733039032097418380003129034791106268515478018459504146907136000000000000000, 1752333402347796020707334946930303324268568325975802435459500078225869777656712886950461487603672678400000000000000000, 21383296773925172307804664047285335250277273725834644286246931072681430613570793673633682601683399475200000000000000000, 169818047443490885977869554302571396366360200515840936325782187042785290519715099635614156118557930291200000000000000000, 987412717872066707834530638423083589538771589923080094687379559677701531023991637991830267784291837542400000000000000000, 4483914795087546868703154091261793958291528000253237102172575545883694857639458440108793985482999270998016000000000000000, 16565530524741959567039030466376699675213089898368465789672383250261751509722224102493652050677325099245240320000000000000, 51215509867092543526021752567023844203805812313806882063169481022672091871254930142178440127686589959467171840000000000000, 135279638839475236569201598468460414262366811464518107242710253116489584748177402604839528592734442367783796736000000000000, 310153517623147925149623390009019282101510172519918288209268831098583654716387500390289773441804793704506982400000000000000, 624993759794925627905290162370688757939038283218057473625086291946951962615796219994071642980712985709638582272000000000000, 1118271982015000968863523650196189222099044986801870001701933737073211546735480689891987295381525704335842869248000000000000, 1791662169673177220975689663018406144207152941561956286940670694566212152830122299475913854147587927856487061258240000000000, 2588776582460276806569949667429656206334874980909414310890935362273929193557871122562756489436091231755516940124160000000000, 3394006336123569673546000455691709349782741259718316203229778494438605605051209370039417685104424975790520076861440000000000, 4058914573711749639610565221379453168634563486957801034377460320137932352085320627694062410352046031658557301063680000000000, 4448403705517981410475467551010776813036409953717579391630418817399410210029829315440276447276403037563315075783065600000000, 4486249493613491504122862737928876618662201072154163007601243713488697123142295546104651905997486973329321750849126400000000, 4178740913529064181634170651763041580299222307785215476485879502667128345690115894505009268125366221376355011081011200000000, 3606858792972259553457409656481554722328929000366259370030352131160245021622041036272303340563892071248036190643814400000000, 2893603595363344358138178944177849002297358186760675568967284102340115567749211587564084120078842919765518731832197120000000, 2163540541340745329862526537154203410325961142224272028917231323936343927643564039909394173810698048753888183116103680000000, 1511466105566199445803352649794575996037817977787595480818967330727278901166637235968184198731030541005111779880075264000000, 988882879984733062118711718784765767094732206633000682693309162616297921693125484687695987265715469971742748810674176000000, 607204940725351093404660376206473077188371782718397601269560414574295126367682789108572335652303176409864063781175296000000, 350618525390034585669355606443667630731843760990380139953969910175299474334501275945655206763410494146733834908655943680000, 190743796349097494717555525322566843138343927680055337622459783338042229835192829623145643751668947112883379230272913408000, 97934786314617262002439895889097618557160802153838537606691546101274191239057685670786430654495664919733912716481396736000, 47533857926964482480937979889807282882902648743582203694350970492134001628514363887979996206100447330708612172915041894400, 21843155841658935511348955874133631917516539110679328037989044148692430787200750475270748009315407689776499598360051712000, 9517060582469697804402136881350547483618959111370443511964730595998159813867208059516399106906009425121278627564004311040],
   [555354893667147661947247690873296130460500115616946618007164640176198729534281314941223179148240879616000000000000000, 14439227235345839210628439962705699391973003006040612068186280644581166967891314188471802657854262870016000000000000000, 183389555359156209816879320156254276529546880698767773747909217950467892277233777842559194386763196923904000000000000000, 1517041050077175099847723620508663192111333320200704306250528495228751687524175099094664774782504566521856000000000000000, 9195331582402700441166608556357360976769733141433144069033860679614916898323882488811380172391080752316416000000000000000, 43563521607974912444931499135020055989563175420164996796959425347469089681563170887194963140858721551924592640000000000000, 168038633082380533056807166540202863163291658266493735224119157308334710674261674560593957669426396202952294400000000000000, 542854482163668912648702219945976195663927944273001877043953354317020297265756879691754987881842695018035281920000000000000, 1499445049196783762752075244219315885947020176785867661244096183300989376715545066816896981440712775750163365888000000000000, 3597712796595952374039683119310833248654388958662870431055216781744860247920952228322002259742766813498956578816000000000000, 7592929255487352757879844605103842035300749551426877429764560254250127242821687962940471409472309736580948846182400000000000, 14239455556433527479181479672716714166670940005391318250699738496872615685590452969790488332565341757294934962995200000000000, 23929755782333712413058497209825887413660553828279957908938065300998549605149052841591626603489839658108505208913920000000000, 36293751738451102158537449504868591997412964671032616665457540239962889167942198902114180265277668344677525188771840000000000, 49982566973830620206763144218809089043482829968450976235099947976114389928403947859940720480682518921039024194846720000000000, 62833603715662243123738112363068741320914092235430261144042232240360686702988370629276183112548883932702544593158144000000000, 72437526521659438830662674698884959806574700250508227691249287671288211826748295169489252767154935441531109907418316800000000, 76897947864378924812270363423398805197740842014574251675973842310148654155861620074190901814837797733200973662886297600000000, 75446011461268656998883223838622081754394051639489470128613561757373298953484462427275746254668562219667953735958528000000000, 68637257234489976307842247102103768033769661190650244907911448981673735414765146561130138744738421136591446756818944000000000, 58074146299379055817982394230046429386335295078236621742411247402675721694133787119765885898663151832662187159815454720000000, 45823415588388499561361548048200715857880173751525378542563818500152473946386053174832392372002677919663267049168175104000000, 33803175675734992135478932882443346671494177658316380753328373031514815471872535048026324231749495008042795839722094592000000, 23366360830727896759795599169807503968064235467343996623111527650312037497203138233418032532254884612141620100752998400000000, 15167413482623806721029107334510798909352694267442800696268955782156170300959633708524224722899774122013734757529026560000000, 9263528316727677592870263606383830025851637228879621352682202665311304433981827709762931278801213542345249381115825750016000, 5333167291126740586689972638088840658273778764706554290212635575042300908788253728515288898491416597697103744771786014720000, 2899248684281876650347240687493121751544891797519006166910943878951381102013927855690825560513506395589256791311041691648000, 1490659663876011291446096663620999910724050295652191868366759701970187967476775882398270687293659022270933895759512417075200, 725978739370719853069405211786421532189319470418171334092997717835932957104258912716837818267428729687944196881224459878400, 335384985186192993044762906985148807620407656732480911935993513546004143166029577588920949040859945877308545673624247336960],
   [4196014752151782334712538108820459652368223095772485558276355059109057067592347712889241798008931090432000000000000000, 113292398308098123037238528938152410613942023585857110073461586595944540824993388248009528546241139441664000000000000000, 1495325847747633690875362867185653372374963126266086462682204602609858555573977693312802930910525275504640000000000000000, 12864064384354276355080702684694554744906222262103734528964736352544193565036361019615795853011172110368768000000000000000, 81149105258667137362686691138620528890036797520633772391892239496316946441394977075538510164298178244902912000000000000000, 400396878114150592346378747926387089953799850710598039672673750782846671016851996722569633553073842753277788160000000000000, 1609694867831597186291820891956110290768945077928103584471577506812952882537942418596590188919054647329596375040000000000000, 5423739107076779571715397670265057349960922530510177731514312257062022974594706939754676733529305064343538237440000000000000, 15636493567697680000089526191371152858753845020723587093907442714937403652492503735235510500919189221930270982144000000000000, 39186725452706241775370359243295735269927638592214341499661229427815755333441605407035975069072600677127674658816000000000000, 86443603559997622033932975339272333259014068532693506161166161629877833468922461493254608614320263675322258423808000000000000, 169563310208761789711241011847861824378456437208360994883181451702439985862454602941303425198364145135956099753574400000000000, 298257811254036630880419103395608415624013752022329784611529722841270846653473044776073879557284747258003424710492160000000000, 473801219964942084919458292369773503128125834367124598107608658903616642846920615164884531427382328439165979040153600000000000, 683887240271464122298788641966887204680201065576809220014875883963574159162091370654086624239505046023552876737986560000000000, 901665035285939492266843170744652683002362879614816345197045309403613679607622371313186984078393112423650096696000512000000000, 1090898440994385073966882161225451717530390030332631978338585351673833032067543864778481238764556095288711040316368486400000000, 1216122120186641841641211152952064930202916924350369166005989151125066388184448678472492912460059237809132912968204288000000000, 1253743299060430835290740961135613760160654939944285815770248458298371396714364568236646259314448062364550224313266995200000000, 1199234232991028050177161957704939931317609681802326405610289069551169927093978309333840964902152642600655948628361216000000000, 1067466023998858379967867336336533204925933588318990969623813517271125609707594125394200061657857449985221053672482406400000000, 886613996708846269128269814127030130545559873389963622771800563900336024288733906432772292061990387021350993054614421504000000, 688846745471430541809365762975891344957224698626139678760218028396289775881796924144042181870908411489724295665980276736000000, 501775584608621822726812577239359865968525914161966333979896488648133654001681912732485443852667626728282949817970196480000000, 343409202733704078848778711085648831576799810444967667132601020110162101951960889259418924112486714176654950858110271488000000, 221248683606178989891382068300599521897017311208872211976563133731421604230263411726774724351033207412526332345629953490944000, 134433827986273925412982922420715793501363244396936221922084157798249839417637919055566550459927057911110888843933527310336000, 77167880033894715708305524307361512289245829461667913821964461771163341407881883554233147521493745444995952492284682960896000, 41914036942317217220120767627220014387505357869975763579073265237255986796624523573492425139708777925323667350085537733017600, 21573993809246995655852141420789881650303119111029154170569094579141200850739227493221278981201824968285965155772001576550400, 10538175456100824266437322919963498665091041049648909316404892433182594276144563471237207512931122973067113995667838095851520],
   [30271249283380715414711882070776173206370752333787217241850847212143911701916222785843815828493002866688000000000000000, 847594979934660031611932697981732849778381065346042082771823721940029527653654238003626843197804080267264000000000000000, 11609381634616859251881550615269482615665306009208190574658168222950246955539618480372510974351025178148864000000000000000, 103712107352319932371987474430734202016014714818168638330972635260794969097624474557052706068205147032387584000000000000000, 679838655222710253544263187276989586020362955332238339910152437733170997614815547991470696785960832279248896000000000000000, 3488000301268766894697807881280688466999083773356417319264835316288161399628363274287452662646347582542299791360000000000000, 14591012331742533371123050963971575718313737566239232178643359099613489567498834222410467683671038767489508966400000000000000, 51190334959285758332057020923505183347641864575124890946599564315098329965257200839222168735404467585492000440320000000000000, 153767868966551418309943884633634550518388584541420286960504424290030952449152744695895713134356128807582917722112000000000000, 401781484516834045513610865194731100263455549736734984052355956313486124485747738767218469778694376471210997317632000000000000, 924684676932814654205111844230412641214159763007317722541721365898305665133501902882867095442634196177366471304806400000000000, 1893584373719513189955055425315029773063466507187521000117999963552999670233912053803817844781770300851474220974080000000000000, 3479487246157815269464784054116493578317252185791547443780712670308768644034260377624282275685802605268488964622254080000000000, 5777833844326305541063080599152236612915890192024382129812184652533998904586365458514650851892002807794234083550167040000000000, 8723070465858767025760942238688392783973096903566803509271518693900584653039409180792475352247061702116684412412231680000000000, 12036828526290538455542625878392056610969803819823269801893245206592632368471953855817821119397710909008339123218415616000000000, 15250854747415049436940432590191752357370337427617148347108594717811480005428602080967226144398252890436816809028170547200000000, 17815005033738304107565738121868600674326980186142768501447434261134834082695609619701416130878596236021427467267447193600000000, 19256030127142453328300519373937712556171534118633524207542992599688370337704073647953472239305861147032118396458316595200000000, 19322192060685943708149192479224590312117575354723249124725914889149787298348527812260070392743362126915726911344109158400000000, 18052602011613530679938190329842101363993310614752295519631113692376995092041083934139283438834314551150466853113744588800000000, 15746605829449180614129236223918468637960697624308613463980940369124027737640922853582729661078353168709403287861485109248000000, 12854906408928416581216064945013516226446663167828695271204827814956631632672488859073590820051914479130600034888935538688000000, 9843988118949123822121802810806833569365204683317813712851547148005652124535754696583921167411691551783310493515488690176000000, 7086047008973106457412085008353906805021510813787713147891684440976082677202358885734092234844100924248055334091060412416000000, 4804106561891271276591976535365161469711601954399733020790246176396218799269460749885220106485778931598857928790344680341504000, 3073149300434262911529188825668942130768658791475903841518266246071258808951937925543513182375889447060645269904530446745600000, 1858027881338762076661605110850307989956790744979579297089164417358780523779568621987837977224592084232180784192142220197888000, 1063426002350250127254270856592640044240940399985911105909596318955312333244867512604476516252269449230734769621471953997004800, 577027181202061172998389133319057873238427600266217608689985125800748806450350548623870425427990877217488433023754655550668800, 297255055187529668015730681060812725290478716650081027334073138657352715232649975086932610059109061926881872261954108905226240],
   [208767236437108382170426772901904642802556912646808394771385153187199391047698088178233212610296571494400000000000000000, 6054249856676143082942376414155234641274150466757443448370169442428782340383244557168763165698600573337600000000000000000, 85939361646637141281687945516679915350842320897220324224797818601090451686030662405007777928843717980979200000000000000000, 796151070774115087904752387108260253413801128451234576095154274724606131953402998327019389080519536594124800000000000000000, 5415357909376670424816573571819419254880824002120548243959281783401028040053803060888183816161726077442457600000000000000000, 28848639763826762550165856945744687589485282384316122969270752417513997481744109841529834128355684383450988544000000000000000, 125381506175838166838593207104567434166322229514545070133561733577764378350756044609975099693316881759408456990720000000000000, 457305061806341225783448002017441545094962553980492895786392713859895046979453850004792471022750659336838536232960000000000000, 1428969454251440726758327976664985023509240016670508438957345550730194987065598864921295008782542178222283272749056000000000000, 3886458736964495436911541510036060173196664524450247385610424046892038451215822210672583723147600071547982423523328000000000000, 9316006745593457779184502915804048154013066295935627645005543780594364653648650741048389877455992930908175129903104000000000000, 19881781398343597454012806077920645542497500924743667362566223702866928657254468096357180548630066790421284220462694400000000000, 38096038002870237944222912747061739197009181519983676668354917170116464336135835312832683205567097378931669199371632640000000000, 66005408723126836905392150542107775435360949978902998096869763302680608048346435724688488913547331133021953616972349440000000000, 104036557746921972985779987025674098386372991381215523020700503991071899434197452849668030605197266927516145336283299840000000000, 149961197415757354906562754475612425677544479040800149243198050749576982367915591962541530765584662889610182357113896960000000000, 198588910856124748631070241941163539306442757581189423439797000962305413820428282364695056220852476069277161508140849561600000000, 242593905854152963496923389586305221836576058926368494037834627377961200466518274255364865553474390675739358066762160537600000000, 274364648611269818521078156227545224666417126288018621890817939446420874128218243083817161793203459855895904711399073382400000000, 288213679071114913530684490661611879079889763295766906540227895009610657935413387168958087066781090520395768361659033190400000000, 282045392898780910964788072542775544627043005372743108465268668464792080482150934035903440787054396401030722540011436113920000000, 257813784459899440886026021520144434305500458693637344945678522330245810657986316139827971244161691281939238619024963141632000000, 220669199312123725320720956942952582624366590763579927416725598851959489329999404279329106432740297613148637478247731298304000000, 177257973418147546384410459959275535132695664611280211008886635360858803629667332602479189557886591632019074326763128487936000000, 133907070233838400465301983972357921768506143103747006230337019687306448521562238115865094665526442408869006013938039521280000000, 95317880858419718219907028233467892125342778915903508156244467345533772420136224370133056122789944757172074392387250972262400000, 64047146928855792904196807462205700921884312307788544451340014415338479895299121119635023352339699453290820330854832131801088000, 40692045549854911760166221991454497456589642631587567477368770871526061090524908444148479530360908326503990505513417393045504000, 24484275090012260537865973297835058733936527426679916499845192068493044767026021893913243944491736339336762571061952671802982400, 13972536115701521836621345005527902435356260806234042122739692070046899578963039477727363355247388382089227441363362419782451200, 7573182368477539424265576460915218572570584815321174162780593864235414824927445958633990744723492502190901906720093304719933440],
   [1377863760484915322324816701152570642496875623468935405491142011035515980914807381976339203227957371863040000000000000000, 41335912814547459669744501034577119274906268704068062164734260331065479427444221459290176096838721155891200000000000000000, 607344986708232753887742038822999248558859034659771685034599447069040823713471789315239910210244517140889600000000000000000, 5827314939159484135104646045236701257430224585617937995496316976540599266895710569222452524223981185243545600000000000000000, 41075577330982873219167714145005020275821732168946145025478033709277876600464027406611601981065221878526771200000000000000000, 226891940938114995804799015176599996956741417600612567902712045507876132710872947316491952064240028152955404288000000000000000, 1023098945297102519980802174924948196221002339908891175464696716452506743707017322949727601555380545748097522728960000000000000, 3873761593652247611779065104193893370186049589392510213803921801543011254242531413532559361422036847175194608926720000000000000, 12573134312027037210021459836244725857262260180303265996225402220939063539469125897250966851987597456536242443255808000000000000, 35540024039598683615448709670711622274202514354205110487975868414161219057019375376602917841405658768894971483258880000000000000, 88589806608577897585241668044960510197945448762627094082771335637931208499267672556651051046592112565746106185547776000000000000, 196718131727392444908053314219241881924315305288180242338974091344090369584106247085934920283044011411686064209788928000000000000, 392415464770900834807603735485545184721973047909226534430715240758142506568570362506795957924574312277348380744320286720000000000, 708209934006015300420046555611618820028402418633787544212831737878857308326878165101730749870459273485393614047836897280000000000, 1163376384744355057483010801409596014947717709112431940932031478001140500935367748444836291253094208668596585462308536320000000000, 1748625799368769734384410776444796484851304435484193368501955672706236432613371668185562425232033049155094419589447024640000000000, 2415932046328373636520917108603227308535181376448276634200766325850261188956495713006386870106729539766377675308502142156800000000, 3080670480788947269967814351221374837005194912525862866963749960400754184222038225649318456407117713372166759481827603251200000000, 3638720859583888942871677878728206437204801187261138985632042174406062726264377385489476188127270463197686316215698037145600000000, 3993976631855267497849927562634894345565486366992822013002677131376844182604960664620970372441134423638295211374112092979200000000, 4085928792525076720851126190444599968064550747548515176859570162436743403583140324689582425722494750003793087133363061391360000000, 3906290836212610813906874488637143398158991366597408442036311767941842183418100619197676801761044703941323887056952607375360000000, 3498548010031996501739419279487332462949052869165418036796941374684078292438288385662728738550447930559395710376347059617792000000, 2941953222688983504702511753144579141364883460876798273981509518477116976067800998168478053750690352510895707959697665425408000000, 2327601782498831807376126780699342969183734698726557842892891265887540899852615551853641297729889496703058467616565302919168000000, 1735965934098658171209937977287429502857269428242759464681253606815533560685546698342405945808104215441865782800000083023626240000, 1222671698716532096555978745684308852416713412483391615510127548723125746714784582345131964781335399918998082062763670554804224000, 814591036063149566423023581754000552665631400680972956009001384737954425372075155496442089445401055898063334803968833448050688000, 514173151076726668888995062958293535694602433332440837396388185993029637794548973292278388711064113171019254306811094638998323200, 307933343236537797510692724017764223340931655927485093919727166759854291973647416733278442928105131113573561873305148564963328000, 175219271819381396288519494994452087715424031073320936165027740589338053027148647859560787934995465380081196562117038921870213120],
   [8711654743711077521795615271803349868689923296771333531492381747192294589009749898947176897828375641456640000000000000000, 270061297055043403175664073425903845929387622199911339476263834162961132259302246867362483832679644885155840000000000000000, 4102486278294822721075983572101771612277724961647078359721118126447974522923298108416213164836198463737692160000000000000000, 40718710617017280150685586619406504479415041382467690755455827928419677961407092294679730127429180919214243840000000000000000, 297070970344660106081941925601384940761555854867802660127681034775353321241090431207182529961012428955860336640000000000000000, 1699353154231568196400703921300075221260212106887746665133330065665031478523828376750750713682544714764594551193600000000000000, 7939748818850852013709498901283348944198065674916804953504622621672469078395210872730525171921545442175601428398080000000000000, 31166084223135424725503295288235714674998023277211776784140087629551841166850728687043669554050833809995576356372480000000000000, 104927083140540071860622658407303830180353871317134163194273109750013897231868432629457780674014836662628981139308544000000000000, 307814719876991266082663425045091895898284070607700700262573181556815259736930233218885890165539279067472416911392768000000000000, 796735365507518802079587546596067936582639544695050728642822565263445289174577093607863659494910486029736881279729664000000000000, 1838070923242506524864903665825693268912761773578742079705563497224449441641462967586716522817904155027692123878483558400000000000, 3811341630907896951889507915667920698516895975504601090050997370647472124161868153234216029084298404130205143369997352960000000000, 7153708532936244719825490816976762539055466345587066561307592462784247314907600743533180346945883092864696838196528414720000000000, 12227775409707280074319497092826939540888766833544141536046687120159943557680698283893031490238930333423459323167595560960000000000, 19133714782387037033341515734453298857393117463253051427624675045900917536427746084471319778743637335309045083675442544640000000000, 27534426658502645512073224813091726116062997873981980504133019623847960196237490826573853495902215386228009200490987808358400000000, 36587730318840935962479095385309387227013860926639972927833899320959338457975001964882551687850220966305045058415514930380800000000, 45055100847211172554092752232755035059417315604007839203625168682908454936821371953437017067368119399028841379453089087488000000000, 51583145521549894495876774043887818010798009018522936855104471515909599290573594929056042763847232813969809716548403724288000000000, 55067846498657614477071503499765483283837421709304647807622272415283394294126599798557317679975529318013138359523888259399680000000, 54963014463061703822121397199817643928732645911116197128847845904212055845123701130488684538743963015120017495221843726958592000000, 51414051386385872849379646218897283297992170965863263137477160993798360579399563425318825865293191365235276539387381763014656000000, 45175477516304826131166730995170281151615131431772110514039953525167896923707821062098269737277782416848394294234583096360960000000, 37361925268216508509084417555850733193229832438325057117061673460071857946976440851532475537919734706536073525212438887137280000000, 29140131638532869920639649535589238041713051246773402381372199067493228879489666414952371556530825293662791780298518691085025280000, 21471465050229395889889126038685884988771807637883452000980008844098606195951935750344904564909765116285879807998403129682952192000, 14971328396276618601164220065502627213088244744625280962715831912178287410924074423599916820062743176170744374304347302282657792000, 9893775174344149339584263571080788607670419761820934306824913974207385300921690088962933574690221647453433536184105302530562457600, 6205832363215285102165341044983423188041355052814866946531048157185317404306801068658631294400593279834229896628670802473202483200, 3699733063332643342865464153828789848060251515856842385514628224159117045121538088949885961676406996368585942279002831843607183360]]

def psTable : List (List ℕ) :=
  [[1065086350430897938467371671452590640736534093614239481913507545140428800000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 532543175215448969233685835726295320368267046807119740956753772570214400000000000000, 59171463912827663248187315080699480040918560756346637884083752507801600000000000000, 3698216494551728953011707192543717502557410047271664867755234531737600000000000000, 147928659782069158120468287701748700102296401890866594710209381269504000000000000, 4109129438390809947790785769493019447286011163635183186394705035264000000000000, 83859784456955305056954811622306519332367574768064962987647041536000000000000, 1310309132139926641514918931598539364568243355751015046681985024000000000000, 16176655952344773352036036192574560056398066120382901810888704000000000000, 161766559523447733520360361925745600563980661203829018108887040000000000, 1336913715069815979507110429138393393090749266147347257098240000000000, 9284123021318166524354933535683287452019092126023244840960000000000, 54935639179397435055354636305818268946858533290078371840000000000, 280283873364272627833442021968460555851319047398359040000000000, 1245706103841211679259742319859824692672529099548262400000000, 4866039468129733122108368436952440205752066795110400000000, 16837506810137484851586049954852734275958708633600000000, 51967613611535447072796450477940537888761446400000000, 143954608342203454495281026254682930439782400000000, 359886520855508636238202565636707326099456000000, 816069208289135229565085182849676476416000000, 1686093405556064523894804096796852224000000, 3187322127705225943090366912659456000000, 5533545360599350595642998112256000000, 8853672576958960953028796979609600, 13097148782483670048859167129600, 17965910538386378667845222400, 22915702217329564627353600, 27248159592544072089600, 30275732880604524544],
   [4260345401723591753869486685810362562946136374456957927654030180561715200000000000000, 8520690803447183507738973371620725125892272748913915855308060361123430400000000000000, 8520690803447183507738973371620725125892272748913915855308060361123430400000000000000, 3786973690420970447883988165164766722618787888406184824581360160499302400000000000000, 946743422605242611970997041291191680654696972101546206145340040124825600000000000000, 151478947616838817915359526606590668904751515536247392983254406419972096000000000000, 16830994179648757546151058511843407656083501726249710331472711824441344000000000000, 1373958708542755718053147633619870012741510344999976353589609128525824000000000000, 85872419283922232378321727101241875796344396562498522099350570532864000000000000, 4240613297971468265596134671666265471424414645061655412313608421376000000000000, 169624531918858730623845386866650618856976585802466216492544336855040000000000, 5607422542772189442110591301376879962214102009998883189836176424960000000000, 155761737299227484503071980593802221172613944722191199717671567360000000000, 3686668338443254071078626759616620619470152537803342005151989760000000000, 75238129355984776960788301216665726927962296689864122554122240000000000, 1337566744106396034858458688296279589830440830042028845406617600000000, 20899480376662438044663417004629368591100637969406700709478400000000, 289266164382871114805029993143659080845683570510819386982400000000, 3571187214603347096358394977082210874638068771738510950400000000, 39569941436048167272669196421963555397651731542808985600000000, 395699414360481672726691964219635553976517315428089856000000, 3589110334335434673257976999724585523596528938123264000000, 29662068878805245233536999997723847302450652381184000000, 224287855416296750348105860096210565613993590784000000, 1557554551502060766306290695112573372319399936000000, 9968349129613188904360260448720469582844159590400, 58984314376409401800948286678819346644048281600, 323645072024194248564874000981176113273241600, 1651250367470378819208540821332531190169600, 7853747288800850507531704263174940262400, 34905543505781557811252018947444178944],
   [8520690803447183507738973371620725125892272748913915855308060361123430400000000000000, 25562072410341550523216920114862175377676818246741747565924181083370291200000000000000, 44733626718097713415629610201008806910934431931798058240367316895898009600000000000000, 43313511584189849497673114639072019389952386473645738931149306835710771200000000000000, 24275093070237548847568846011856961686786839550291208191945359466325606400000000000000, 8735483217450747925329893325363664238440807124459454150827284382726750208000000000000, 2183772185256165601893726352482448227143466916846936293310347622760841216000000000000, 401099000983652429338873269254766657384172803823561212150952145549524992000000000000, 56404515565906951517539657130897202829704550899847757434366525100261376000000000000, 6267168007972140645674290343457042803733286524207275047962192660922368000000000000, 564045116835095229547940526422485166118101373643118885424700904869724160000000000, 41953768988706277994782802754658824866487751646715157850664559580282880000000000, 2622110561571323422162289175581658149299085579071239154641977097584640000000000, 139639023987686934005615186885505354667664919010607657874279502970880000000000, 6411995999427877299541995630246018779273697105309919979946702274560000000000, 256479839977085195035187636129538517355271248419772658499478932684800000000, 9016869374194284603008580219084157899928767968692694475769223577600000000, 280802160442036140630207566983261212797634688095741564817716019200000000, 7800060012278780436949705739350970608375040976531023025772953600000000, 194461329946008373089541897444066497862217610299740437400780800000000, 4375379923785188385877416191959288932183034656463184015130624000000, 89293467832350783365667730673699304126826417988407438344192000000, 1660415724155283161717818006331310933123710160138997334016000000, 28249038785250564187939311560015978921625550364702932992000000, 441391231019540065436418938036595286236103792493789184000000, 6356033726681376942284220219585125106737021920783053619200, 84621750799012414912067706343379110866228290822366822400, 1044712972827313764346514461946284249914915562114252800, 11992878514599265151937027712161613938725959222886400, 128342338443987379747245242401281417636889514803200, 1283423384439873797472452423286196587234386558976],
   [17041381606894367015477946743241450251784545497827831710616120722246860800000000000000, 68165526427577468061911786972965801007138181991311326842464482888987443200000000000000, 170413816068943670154779467432414502517845454978278317106161207222468608000000000000000, 257514210948625990456111195231204137138077576411620568071532490913952563200000000000000, 246153289877363079112459230735709836970221212746402013597788410432454656000000000000000, 155720358150110304816989593351575207634084557971262319986785529799731314688000000000000, 69007076136559905939219339898557971389942357077623812359038118480209510400000000000000, 22516435315598680707454983419762429768807871533859612482626514398281203712000000000000, 5628078359868263110075205994215392539692411750706153138391436392723906560000000000000, 1111668294836624462889495511907968160802967450373622843027187820446875648000000000000, 177864891679476887757551795760632505921048508340750025289752140739457843200000000000, 23519257230529736354559989980095458640554305773354395754195393468621127680000000000, 2613248934251345337554629294257950501101602125672040639727313773343539200000000000, 247408138884367662946478180832379523758100696599309488582600200741191680000000000, 20196581863213277356466609599714224074141945974600153075312178390630400000000000, 1436201360888809904960873153233729452383627746895165369295630985120972800000000, 89762584804756854540105315541147086718424311087740179948096528056320000000000, 4969554864612230500214145406624599900597160155816651407051982058291200000000, 245410116728120099114347262331333823267465822878004972618248093696000000000, 10876902679995857616422702317662432724042955800735324822295071948800000000, 435076107195085911684582312633777005391082605381694785106665799680000000, 15785074183905625884498897691268822838945077504571981248449216512000000, 521820634178342431520525335115671038279203429685989806996193280000000, 15782854719947174149380383194857328613359856579027068583411712000000, 438412631109625035717059286239063452660543554092506294517760000000, 11223363356406281294167162369453172064984530339133167009739571200, 265641736246301808026503515500271218561022110715370851532800000, 5830271303073835524248238930525450002000813701121117572300800, 118985128634159888843122915468218455252628790971281178624000, 2263688535251555460439891806080038004794412879404282675200, 40243351737805429988953776705377537461320890486745989120],
   [34082763213788734030955893486482900503569090995655663421232241444493721600000000000000, 170413816068943670154779467432414502517845454978278317106161207222468608000000000000000, 553844902224066928003033269155347133182997728679404530595023923473022976000000000000000, 1140825824239317347425051434755885975188909851382363178405134748350414848000000000000000, 1565972792452984107863277293610711739282909710416713771602276510118969344000000000000000, 1488292494628223951551056986372769461885191823855781905388051359826727403520000000000000, 1014124269675264970965278699813615094668181417401049758406530590140279029760000000000000, 513844999327778184203683048717179214459858328197520184830580345789512417280000000000000, 200219329111183787667890099318579672326651943447376870684256757392091381760000000000000, 61740381068324964636738880375234815209134842248301653660637896454250168320000000000000, 15430081532674863446668180661533938168040723932856047595121104359433804185600000000000, 3187660452128303954944964308233344259402716117450493722042922586061615923200000000000, 553389965289503488690170313066758567910267943862018096100312579769263718400000000000, 81861179665045334386866774222100104527247069051503708303996704947122995200000000000, 10441420002572522166923208705803835575269404658643223770343304496519577600000000000, 1160155498242813777523983352379757643112145664756942975399929851896922112000000000, 113296355225324790122203050759699416854383801551655081262443618512142336000000000, 9800720274337611825302103904173245310127899807923666215036444295036928000000000, 756228346895887223054510330826314117568828615392952492952425685057536000000000, 52370382405519057047258513337067572828651154334682920225287534804992000000000, 3273148861452675076251982465658343812977397573474160454132383445155840000000, 185552655751216514747130364560692290176171938236306664027788809338880000000, 9584331377349040169607843894140266116752797780499076780211002408960000000, 452945717014920125345507456363102480930652305978412299988951367680000000, 19659102297071319497947293878545863018168453707865040747478384640000000, 786364091826354702347390626765972896658053951676380344459930370048000, 29081512270932521983062508156459444968764110626287791209815998464000, 997308376908838559002252003729109338424735852932642684471345152000, 31801925283976258848507799734795934060794252019544481972977664000, 945360442447618360203956066774962412964189502227721727213568000, 26260012290200212908914869643326978560791816713646768910172160],
   [68165526427577468061911786972965801007138181991311326842464482888987443200000000000000, 408993158565464808371470721837794806042829091947867961054786897333924659200000000000000, 1635972634261859233485882887351179224171316367791471844219147589335698636800000000000000, 4271706322794854665213138650305856863113992738122176482127774261043213107200000000000000, 7679982644173728068308727998954146913470901837687742824250998405492585267200000000000000, 9877639216198825638624764010962564337941036825087620001652053333833540435968000000000000, 9358571355698457955901465366457313645827421631850078935029434901167769387008000000000000, 6706688156505250973464212906217068054754981548924244575060715963763562381312000000000000, 3730293771817456146247141665835046224983162362143900800066728015120226582528000000000000, 1649570449163509008539358953713034777711490810211057906491299212064213434368000000000000, 592511359745059293718701828722402958183173130735532498925235090958580585594880000000000, 176107976560500804523490575359630004908129808970894875688212338988596414382080000000000, 44007394759099759683910510514924088344831990321245923592257921919258585989120000000000, 9372500718671486314676164633266013173691239404199837896121407760003005153280000000000, 1721328249466874404126471170489166268928743094222460444498677384367445114880000000000, 275401748404372857578978605086480088775759352704407217704814881670316215500800000000, 38727697649977016467400915930995684173410354148550907880972735407863942348800000000, 4824174200307944712816222009958407240804036465157446902745414197576938291200000000, 536017515013895852449765329200783536163448274958177131174895261959638220800000000, 53453188618521449622658332768855200946884614411622247539333837232065740800000000, 4810783712596126467281965022386272786489798084159262057942598662364332032000000, 392716919374892719754742264526141279502022866439502921275644759739727872000000, 29210345461337264137387635088994551879781162228125629374556738712240128000000, 1987849478241333473619778980606358513783737706442554055132827512471552000000, 124240589101988608778908238500317574849540145536022841148495764652032000000, 7156257848099318692617107679942909353433329472050553264392147496547123200, 381102486959721701428198404109297710634939664490645379914404243649331200, 18819875855518481346857236741775439949005873380439753622872497376460800, 864177972065092821579081964023121385843313063081292712103157904179200, 36992160499482908609688185545371724178564869965054795147633701683200, 1479686419677491206353986693756216726331923064629603421984777043968],
   [136331052855154936123823573945931602014276363982622653684928965777974886400000000000000, 954317369986084552866765017621521214099934547878358575794502760445824204800000000000000, 4533007507433901626117133833702225766974689102422203235023888112117664972800000000000000, 14341269365624215086136663181478971578557349733394221930689610927810858188800000000000000, 31941466277711326553330490928342547719848330119004991289483018608741397299200000000000000, 52081936739030146839686538806487410642921573779249466382219418325133664714752000000000000, 63943937808748210313446189661312718108512358021540347017321079707796093534208000000000000, 60466940312718730412993805547666037783935736019022462131355831970172279717888000000000000, 44946158053689860238913714369549214740368669778045582084139035444465681563648000000000000, 26774381448643509572574894659535680707743052995371286516640217302925272154112000000000000, 13015723069640533749971977064142089057242749432754783615003834812390243072737280000000000, 5249406419131378319748649766874583985063337856068302323464525291526752326123520000000000, 1782537413760277656967035309535218148836971518330660631280962002016336892395520000000000, 516280258935414015415886281388345999133743664991914508240368553759759002501120000000000, 128999898008426322138782827397753271122412561617363052452974426978556502343680000000000, 28085514861566478227005846415232601069429201152302833371565907763528237003571200000000, 5374981726925986876596337676340615832492140687465467456198680828897519258828800000000, 911263220870918693385744000097448257059111962654488675778834844595392400588800000000, 137809417597743602645416065590490936699643162601550043016169077970779819212800000000, 18705081484562764599922199601657831239642003889940626293001298651116679987200000000, 2291350486298328345486509602627482758475557443032906154066164463997175201792000000, 254593251563740056415932336044654023953609375296644122200194477313929248768000000, 25774872218547720165302080471666944168227499571590781587375976693930917888000000, 2387461490626024373272312758022506708276823940525370839199477849818923008000000, 203099890530893638513476158155989860597825654055825983936645861974474752000000, 15923026133255363806685849751197010517741551994296400466510082656609029324800, 1154183651509386685946770182613947069061966581608668256253100859327722291200, 77578866993506016590847799442499363647255977704326693196231850285282099200, 4848678973385188127891153393245066571715783229791306982055343970399027200, 282503286983532426347984577550175869879139662361878362469963000106188800, 15380734337080593955390399761882220450982397864164670429745485370359808],
   [272662105710309872247647147891863204028552727965245307369857931555949772800000000000000, 2181296845682478977981177183134905632228421823721962458958863452447598182400000000000000, 11997132651253634378896474507241980977256320030470793524273748988461790003200000000000000, 44595402178397347994281844632980292925558846173871232494270097250039785062400000000000000, 118577720194461426664143437427639175618639486361774459227291549345554156748800000000000000, 234746319206024648768160996944127133239017804620460439916577420611405077282816000000000000, 355865923465473349391954351832458947655509645746940035396969304787533663567872000000000000, 422022430981915097529860209697774171291577038413668256815498818133481104605184000000000000, 398549022434146719122735464526014433099934602992433400802786312260308636270592000000000000, 304587057171583701815996419710097202024686249659203751508189838386084221812736000000000000, 191240678783687308983109544558145011393725460367017631254700986332070063867166720000000000, 100055214029529706554760509438739359227813212249622885293732317891551752366325760000000000, 44195038271807979439523685522213624093615447963655445879477144313374073295994880000000000, 16678253212838297857753372302167626900604415999065026327821724624532702767349760000000000, 5435248803370758418172083502351410891264162175069494496387036635876797469163520000000000, 1544312648390435372873284509370225439096294847783741407240900626497852134758809600000000, 385837185567755016967939521063105689696394922512318995494733443603001507001139200000000, 85414895751082097696399417103357166461295609416813634284766790650037145069158400000000, 16868742941507361953561394632359962871299317587987275697897714903771975463731200000000, 2990247867958748067470860135837386837260542141876994495811829854024175819161600000000, 478409725087773318783548933067631335049156487316248610871270749695018174251008000000, 69426632177020115351062268834837621129346579304918502088572219588165064720384000000, 9180199361031709517559421783393293174858621120646077861599703118215666204672000000, 1110635568976646634360370924965804968641456863404555544426089033754879197184000000, 123403179055941421077023695082152538487406513369175888387432896539842838528000000, 12636441007501267365569840015699741427291600893815450860286860984797855376998400, 1196347073192785705841838187533525361146401313814182123867496862701218221260800, 105028981230975591490008949363104393183377917500168463680321945660257048985600, 8573789009094701810230549825532718119945967018743806705402797192368671948800, 652464093943157162038006129749980997024199120448843637260655777888495206400, 46397437473464562762512070815383579606980586344661245124897618572127240192],
   [545324211420619744495294295783726408057105455930490614739715863111899545600000000000000, 4907917902785577700457648662053537672513949103374415532657442768007095910400000000000000, 30674486892409860627860304137834610453212181896090097079109017300044349440000000000000000, 131014141793803893614994454562040269535719585787300370191216736112633865830400000000000000, 405116244249896339875449488953707376110548107847112129340621729869613498368000000000000000, 944610939850429659302089088715505748865523106453705799408770030404846837825536000000000000, 1708719120751225558712208139157988649804054399286842317611977221809836067389440000000000000, 2448783565141424197661558298966102404466874433306747097664932326750029520830464000000000000, 2827140468224880713306937597164476185625677142568250715891078732177230853570560000000000000, 2667331906256205654679688834961634533215477427801866424036362161708019541344256000000000000, 2083428625495433272721532259699461211466236723892842498301529525151071044685004800000000000, 1363712317529534060912827963976722615539498039658569129597543695134449294335016960000000000, 756589365772100152623968430203157303270840971595808530751689277930074223411200000000000000, 359587975457852972765295483297689933361379117763202726207561623998552112847912960000000000, 147846618864860671211985504582005310992455052873988517573669721430611788510003200000000000, 53059662921899055943977139630452787770247130955765641619381292448487691540601241600000000, 16756812767162860881768635258980815704226648427676381856089350417545339384889344000000000, 4691189755719159332881659898708166002361940436414522061300526518139965413942886400000000, 1171987427177904572159627646676954879917543676247937636502217109673128782462976000000000, 262856765897900609937307367185438459511223104003472859125459637642847221029273600000000, 53215027435655988321792797871338094412530136317902496721974615687647758248837120000000, 9772692320517190783450604337444056536010204265774396275527375998489426829246464000000, 1635361064267442347775312319876420907144479144685207985145710330306151160217600000000, 250390969834525308934579755975074203022272894517249959644055524524594313560064000000, 35210036402234808556738642027615798546652987379518012889525708397346165882880000000, 4563127129300074553164700996965329211518463686324145545869133801882865260455526400, 546758449174230268138408957440034499103500664238581999781161957172643465527296000, 60750482823348445837922596547092183279324641916254648403040216238596206205337600, 6276488221910114774411928770597228833939496920274295503263542092542615486464000, 604511473906272249456819735750533033257938877998392099724061923373232318054400, 54405942250512667720737344862483156936936137695163333174089582715430874644480],
   [1090648422841239488990588591567452816114210911860981229479431726223799091200000000000000, 10906484228412394889905885915674528161142109118609812294794317262237990912000000000000000, 76345389598886764229341201409721697127994763830268686063560220835665936384000000000000000, 368396800604152005170154368707228506776355685784153659735274716413372137472000000000000000, 1299083454762009702442123300178121576527148997238857642224389789457680695296000000000000000, 3488814648247794265804827701754482177200187385345878356024560847254742924001280000000000000, 7343688608628070917331800313210068048721453579756168812013561480704679571619840000000000000, 12372594457453809917389315605333093545227793581769764662417289762182772209745920000000000000, 16958302665498305572315341953782978950903306630438373340439834401409750364323840000000000000, 19164847141648614053670980594431267891041409950204460614259016885521776881172480000000000000, 18068333735830912727133393483474917963752539451431327108829533467331873682646630400000000000, 14363526687776560673383635638897186713004237846371953418440173484740844175805644800000000000, 9724533275882120645685067920081753485961187696023132660682456347452262407838105600000000000, 5660018424913379834143658374083896117884125493108859796163513981020186830752972800000000000, 2857130976197531613191707262140863602572423263016441684379263149169320969791078400000000000, 1261139591335731947949461227347732677050609901860529557418786585457850888400928768000000000, 490460963203721242424655235591406197449165328284573472012780993438460398717108224000000000, 169229048213037136457982925022691701372407718534093122362975762298093284876091392000000000, 52136282280349765711813545407752967769489831586479195456651420324615170109210624000000000, 14425361442038875127086073237417305236330513585363557136880606246803764819263488000000000, 3603649137428555908510794535232072660929093908413199989173920914832319446578626560000000, 816763460865814041851059809313612060798847379831941381899044068057464258764472320000000, 168701141526854704428883468005331951521235895071579271754447357038625385233776640000000, 31884327563167294947943337256505054001097618910310953851445292647901665186283520000000, 5534779388041489413204798597426246024862935705833801640882874779059053406453760000000, 885493621855502083854227409939832044115900966781707617229548803301041595557609472000, 130983451282230041315341916940203480036503360505693769468410025236907740129918976000, 17966960827539992769108489207507319526090978526881212402299602503182718209097728000, 2291655959592801180737133313174695452841265097752322933141626702063563939250176000, 272488120565085426850251662686720991088707882553038698625147116765002546020352000, 30276196854927470164940925096072654573013177270689453643116997600466905270845440],
   [2181296845682478977981177183134905632228421823721962458958863452447598182400000000000000, 23994265302507268757792949014483961954512640060941587048547497976923580006400000000000000, 185955556094431332872895354862250705147472960472297299626243109321157745049600000000000000, 1000427561640650289040200457520567413714540909207592282218605401760063710822400000000000000, 3962844535577810736454168459543183653983927016731656454019743107713050502758400000000000000, 12050121653398428382630264338603759065736560062872043761060614195625966862073856000000000000, 28956552959083910672370632942673119929258155576885742870790986230350260601880576000000000000, 56161357039155386643336224588447602153601079369733964645233456250531707411759104000000000000, 89344678641805861513634336307141793790942278954419390610948093477255056369647616000000000000, 118108201353574836164132125313725771938626145811786616653489440352961484508102656000000000000, 131174663250298246878009240755776992099589535749933593884962229315568110272889487360000000000, 123598559157587580431749123447778951330621402208505075709320303769564215564944015360000000000, 99690223877465987815555553007163160834498684234578775998644705071236891623964016640000000000, 69406022297240594429157844997499131642219945354330628060977905510830954013010165760000000000, 42040357085533962336282496081869445704232686612541820386974487001281543397556879360000000000, 22319247533551425543808481795067202637224332697124468084851103332113766951822137753600000000, 10458135546383151977287017014709891767520451245045014671697092712923559440986773913600000000, 4353153645310760313023359374622648252457144897378094004355255723460313989723350630400000000, 1619344035771869036325180722141693967611960737008416619814857132317025950538242457600000000, 541343362494287743444866014444895041368098420943128305921154397457351699032807833600000000, 163467224712034351721140931265676767708387426920892492396111199629441757014292168704000000, 44798457093162058783211936172524943608102869381968513563201329533469132846031437824000000, 11190730007544589976908938039188104941538435341614151666913489314277747368935817216000000, 2558334162655231970837354187752391441827990747659075350062510575580855813101584384000000, 537236565372492842596160836155226270506696320127014804471042352802938770637717504000000, 103984211190487441021392793875664364447919563873474885464519573403937214294680561254400, 18609588429159893980451384009640123303765087432941536267998056158289311344588383846400, 3088504288354884101943260034602443490502016514531770798831085163088958449342060953600, 476635572294003447728272676332161915548598335989669789047530570202320140356707942400, 68573296780923634630939658249146883472881647177295034226789254501736050216822374400, 9219003250492490033948819608292269628537828683718199832130690230515308726683959296],
   [4362593691364957955962354366269811264456843647443924917917726904895196364800000000000000, 52351124296379495471548252395237735173482123769327099015012722858742356377600000000000000, 444984556519225711508160145359520748974598052039280341627608144299310029209600000000000000, 2640823381172921216009211843048659085417876021252722550312864019763225532825600000000000000, 11610316010619274773467812420099391045141146560397432181551710536227749258854400000000000000, 39438777656593377779596955440010564723759617366204535961958740335325619446349824000000000000, 106585829118739195219917015467643186962769054479745261292808068914899581566713856000000000000, 234099832811078013618711421672769448834975843979021642722881662488438141465133056000000000000, 424650719550931598823638845019733238130566351903198137661541100060977947566145536000000000000, 644391602567296850474339421373384856848451960162828033327280072158475015520518144000000000000, 826733514789002782479665989239077099397072178097392815947995694752649040416955432960000000000, 905037569562790733530127856951672277919975643104701031264870961765539111699207946240000000000, 852371305040943344394387859609049259972293437668003868730590325654822683054587248640000000000, 695898901516154330721125064626626790505460046868002029895648934573015809517881917440000000000, 496025265765163056486806926962846738176241982084851093533668934676202132264986869760000000000, 310751436065560815299266560214398019178758248610426116708871447336052024773815199334400000000, 172196582379748011463191676339194187141634631920777348436563941794022446477944134041600000000, 84904306138796362749824856153812112374194559526843195092188440324580364021803882905600000000, 37459466501636396999768408338694330134442547211356231248973716679772157915818465689600000000, 14866025537926915489392834484201357264203424286309241785737128121761202022327412326400000000, 5332727716550198261013666797639097772201276465138647147444683723588251758476440633344000000, 1736984273103551637338490520057658831818624148290981903940477609872282967239940898816000000, 515897694668541913145961312621870422755743979209401093218566282135690921805627785216000000, 140265016691009179979357237327868668443145407284604846064248008361102265664663453696000000, 35037026872486058307803694606148704144618679003816759808364843905348323223078436864000000, 8067855209793770383861695823401555742278339434395093064221042183178904582279499717017600, 1717904747896395310910960305469490821847319057459219910689249811552691286813304055398400, 339244340788482726075944833272239027309402840191743018969784159629989654340640859750400, 62298084844674198263716794271557214372250297131312246749362888771169425701323826790400, 10665534153729393045126978797520669001670561948795898103923373607787999689929496985600, 1706325604899304703769897793294530830619184536516245913924546357604244482228387577856],
   [8725187382729915911924708732539622528913687294887849835835453809790392729600000000000000, 113427435975488906855021213523015092875877934833542047865860899527275105484800000000000000, 1049203782773272388408946225087889609101870897210263942759213320627294725734400000000000000, 6808796920639764658713912289534322658465894921535676817725705663290041748684800000000000000, 32901242570272152935097880714904153945178919649624487380702155399858581248409600000000000000, 123499800167017597859365628882554216665970678493839389601213782534526268690399232000000000000, 370894175458482075763097398162858804431373088506297264880647388618453780187316224000000000000, 910453604204390011110289496597859410470305364848725188029710883036329106858835968000000000000, 1856593317470452353315580012216358384775539580198758794349929102075122400534462464000000000000, 3185348039259501112664508595171704786438496382543611561776622320010969512539062272000000000000, 4646243009902249902738835063882532272184031736633155051484717613016058812860454666240000000000, 5812909742192513450504011236070604222553367712256567281956205334766937508786229739520000000000, 6286501704973611964901155874059153110980634641619810440333214111273641447724637224960000000000, 5918414724502968317582181524494242978668639499830596498184372123318305232497693163520000000000, 4882156788405732218099970318168814312501300150868716817770962631643036066265264291840000000000, 3550450286307535788271354249846413709747904573558164650141424910483881831638907433779200000000, 2289448780957177572962978029624695244147530817688766241363100474189597808472806024806400000000, 1316231721110103539781716914842195584076124382742191715000778526938331240625358032076800000000, 678169114175720937616615994933847287652258525516871818445721887287465258444747335270400000000, 314681744092452055896235984413306854785157416378000236417070714961262616299242206003200000000, 132108541233569904736385712432088109882194774883033819728975376211099986735938651815936000000, 50395328617353751621258942085970767045444179593728069430706723789358562589561709395968000000, 17538959295674898552297597033796289392290516861251436738276856799117174253595052212224000000, 5589983186095179643086394558365065273749673659543148540885888056179004034970411859968000000, 1637345065855188359256594047483573852437489899715716736790409852248418798407333707776000000, 442201728820375035488935023460740991790623383277114994047342935362933989020738337426636800, 110454446779379462772829393286223096226626996991087848617560792696052939826604879223193600, 25590108535713763284999130043552383848228275825700536210886890505610664335277368226611200, 5513776933494505800363827019258623655117991525814187238088538135594942299221282888089600, 1107646707685445924031039624381303363471626923306706408190959911818952438526532963532800, 207943893179610072014706655748547556412686524323327500981016342891770976461831970750464],
   [17450374765459831823849417465079245057827374589775699671670907619580785459200000000000000, 244305246716437645533891844511109430809583244256859795403392706674130996428800000000000000, 2443052467164376455338918445111094308095832442568597954033927066741309964288000000000000000, 17209947379802385252054158824449264348141752984316567809527886225711005748428800000000000000, 90664391559211304009244306740789499878223115090879079627481293365733058674688000000000000000, 372716427594983342029092667174495411810759034473718759152667529172395121591713792000000000000, 1231694157628243222615432755718705822111438036506999294822690909824233135417589760000000000000, 3343215740748847704337249650212695939284611908043210440083329472561281615536324608000000000000, 7575712607817333689619984632248628833561273743120960786782417598912941088414105600000000000000, 14514740090112582706443307515387227827394535178594815678910517636327709969148280832000000000000, 23757719709930741033175691742560724783836558680060450648042015641888613426541258342400000000000, 33509512928760588569068088771701272142734685583776416173604084297770576282467298181120000000000, 41034702662467803510607029995782166122571222959999689022677600431928614430878937907200000000000, 43918789418780371203312801877975838454225621760577705514845798388055014882772380549120000000000, 41334022070291797974920051637934081803776770157925126546661959488212384733134533427200000000000, 34401608588000683102053043014249456036213079057758014253569924778868232246246480491315200000000, 25455032178876584431502071777175045410686044884110080393498620480459092368081924653056000000000, 16829851886115411751658140235125866893617144585630622309563706105688352121481362984140800000000, 9990248872869064664330626514829304609075761418049568292121522259748834909884178759680000000000, 5348527112102895781697981705362809504268628984952487670101289465839051278045936825139200000000, 2593722118451391946841316076866530186870777970425636138299590265079529738561873153884160000000, 1143962152922504030038276647703307604191632546341958612207210798650375468203982515601408000000, 460644746739651661767602896386872551223132274179892671831703819908030102826094826618880000000, 169963699129022735715841035645062945882736756375036899212005354345140108058298844971008000000, 57657590446419099856388664787600085073593393043409791523642841842987115850733851770880000000, 18040609235095957954246555533914144668491236221109664859989611831779809803899894152088780800, 5222020727050411086084132500129787015449561639392388586992915680945988874302484878721024000, 1402284537510853219596909178220927936501795930105730934095513991224421755975976612999987200, 350256121775552570939299631495764905028661679889111829291977983943591877172106415308800000, 81575323260691297369520501720499676258685720620635342717710045980878236128207245724876800, 17756665389146199206987962107392601666299094525050893065390569773628516241504834986967040],
   [34900749530919663647698834930158490115654749179551399343341815239161570918400000000000000, 523511242963794954715482523952377351734821237693270990150127228587423563776000000000000000, 5627745861860795763191437132488056531149328305202663144113867707314803310592000000000000000, 42767960154347804494950947303998383095891923890441943945320116090989241696256000000000000000, 243962601336928356127767301261925322716520696328716803800464585206809019547648000000000000000, 1090181661671210866530616919336548331890674566731068458212588845426032845982269440000000000000, 3931973381547990632431157738593828685444066877212925439800358691440425684613201920000000000000, 11696793948228019360326707688302246091889013327094255539904834676216216401645404160000000000000, 29171837669056511667826032073840679154374554564426224039587979068720816259512401920000000000000, 61779322084722656154021851930276688475590389254678308909300677095297294344954839040000000000000, 112246551160846167000167294643680228863995006209659857927002895976326768370820264755200000000000, 176468015560929732700305949100551441204663551557038163556433791733388706451502294630400000000000, 241822634151163045549621313259199768917392154319708821412183268463946051695885995212800000000000, 290706693797833439042294819817220469782186400135939905608646955922591732636009784934400000000000, 308354784366989951008914806011731844892399402299636620936074961729570221672470098739200000000000, 290128065690275217394674916823901604792394548403060078149730034571436220358413112049664000000000, 243345455233646850983023119982448724851955209175389294053009612710026128289321359245312000000000, 182801351043482741556717302599191069503826976393093520827619925472099019743875947298816000000000, 123532930058799783570508490359106624530052855576983336869178485396895312346440701837312000000000, 75416197250200403644782417991840883095939045272540383568063027227091341996829834215424000000000, 41760779290643577732808014553142552346416882391410165260559604313820228378988373113569280000000, 21054884729611352085948388380984399695335045186316414455903790599982375048558266401423360000000, 9700448322570200553670516269358005138702917471203433211273882721101184283781772943032320000000, 4098049426786253704710654402830174429335789029976032638329812953755213681432663645224960000000, 1592648498525324883089765050707921166268407649080887324392124598312035963425302385786880000000, 571152867700607584757474555855033696598950767243901513486918544550911071968049402380025856000, 189553174231401762634054836756916507842692010337167254348456959257766459529635643982348288000, 58376793507230065629537944554109447001063560560205923779923271285504484121692279557586944000, 16726126081577506639651324305405665271437231344837684183757131442874739756810114682585088000, 4469377878395723673066875569583944639956097431280374582717431869932124487218703835856896000, 1116310666005091168737623255413230276849784172691674053031713071565333432862051194864926720],
   [69801499061839327295397669860316980231309498359102798686683630478323141836800000000000000, 1116823984989429236726362717765071683700951973745644778986938087653170269388800000000000000, 12843475827378436222353171254298324362560947698074914958349788008011458097971200000000000000, 104733271481230919533005570421524500115955940649036021496108416219919523040460800000000000000, 643135500911551597404839597277436140966789871325582275366061485976052023741644800000000000000, 3104194893460574283470576097274629288176160662884205842053187951150623270006423552000000000000, 12135170062075639117237181122633041734299123794544074632751535763585006677599977472000000000000, 39268921317719390210242916773553083566399901558297220060298160858091793866626695168000000000000, 106927449159644845275912922341021895176330427612540723639942701343947951233461911552000000000000, 248157319523017778377759541633863228208910699696472875265607538877706815689984049152000000000000, 495941233113844718665208674434972477071823853508460330162414330218183432462535669841920000000000, 860773097153807740383840963491691391222345538556262908259981268757370990255615896453120000000000, 1306866530970587614666374454396109547888160831319291284638161693583522363015757383598080000000000, 1746535605754445786889994742777829377406513602225673771630762704986569556676864555089920000000000, 2066076924648515128003359001776875080102096353467438205322567785836882613376611432529920000000000, 2174377917877954429835274021699836897664493187271360262567919431402480265247126109500211200000000, 2045371885672951868202575110396401437528694140804767709117032213481724394323701807657779200000000, 1727260802216450370953692869741836416654280612308909537564711318304777564960238806551756800000000, 1314883048014631171859733209963547192733405487496529148763533764273340242571601932137267200000000, 905870973334601877890122715502581575941936492625440101171822665608355181675460617777971200000000, 566920957865098251973603381828781465792594645716395694341723411271333593204984546997567488000000, 323450775464289832735317012050739651391175243654849630518624912995430955354776974611447808000000, 168812386057959903535959523766930114578753915560233936250101354049847033308568351829655552000000, 80857754015061757485649790744428566508481654820807543884815710717673216688620882863587328000000, 35653506730367965434095727493670924649520618659733846894564751395057307237067672086642688000000, 14515114297833018904426196992293857005770605951312306248233406766344644834356191290368773324800, 5471228218017101656652410853128209784904620616514327102488405480511420799087930579805326540800, 1914432488222784128203534171743068737175241836287861516040491912149815603905596492382155571200, 623403729373752956287361881575425390175791053567335518379635505202522129737367046557846732800, 189363981977141767350134261637423264656569553508376153803883936346325585030535959286697164800, 53776518973131143106844034775031862292081630451498317160872540067241896290149029579442880512],
   [139602998123678654590795339720633960462618996718205597373367260956646283673600000000000000, 2373250968102537128043520775250777327864522944209495155347243436262986822451200000000000000, 29072324359256079818533129496822022266340406066566315653003732094221588575027200000000000000, 253212693568940141911532313826062103231323128575240858102465612185725899584307200000000000000, 1665432987093330607620388001811356689095123185340235811194017225917405625896140800000000000000, 8635152920615779765411252350020293281316643318307370676006620383404880504645746688000000000000, 36373376282213414706070575581047227033429333066317434523072684082791298039275323392000000000000, 127222830743580878407536667823113530671386377423634197931943172319173509969212342272000000000000, 375645097956606074933478734937608853375865883992995830858048698008092202126752612352000000000000, 948425604018835443965192981489262959329206482813334115591411759229264176842987798528000000000000, 2068790971332651934103649967502559581846983300239635593125988617375738908603126088990720000000000, 3931870603736659332725395239966244877270674438125163313957285616523512566932652823674880000000000, 6557731969094465263747960775894755565976048392528574137390663734509501522390987288084480000000000, 9657287059833343595651909321938313668550031488407779455677197770322323288318765464289280000000000, 12625852435917313864619311377954269281060919881642579823410725854996794006204819250872320000000000, 14726139327061416178565696352391198111038556871523115223943334283254671407171312426994892800000000, 15391386445506757183906562251315044172171944012529886463643427071276864956728733693326131200000000, 14475262378744792568441063446675237208023406754457832650737979117545001885521876811461427200000000, 12297725177536838979832589231053159473761113585563666312971683598940931516773102987195187200000000, 9472683513584964821736579086602922660466106147812026853005956698011377031896119888366796800000000, 6638881782044591985790870213132804420165807488652879557991672280255531455313569470279057408000000, 4247621558146636896417837577690615375226795456187818440943547481860345084148032260687265792000000, 2488956437435043206601742176434043009446320986932990228315417144803427490218904813003866112000000, 1339800231840777142732533019448727637313947052958345634497711853398170994655026317572964352000000, 664485397961182552463501476788894196883009305278381883436347029754141918350527548146843648000000, 304485565511017926702640419866912327472463458725203774246665056057573630840153171869922702131200, 129252831527553135746815013350247612392961954344412020577829044118590810749264835681387859148800, 50957248913441825943873370638998676023365097254167676233554832069410554730547728300779556044800, 18702973194705129319355187284433349862774688715006319370439783098088037548984556478018669772800, 6405423576805025025053161099116476511922189454142262660719583301233763537218938665128112947200, 2051449700627730760982296441138838200196933909157645401557736675757857234237977027165124820992],
   [279205996247357309181590679441267920925237993436411194746734521913292567347200000000000000, 5025707932452431565268632229942822576654283881855401505441221394439266212249600000000000000, 65334203121881610348492218989256693496505690464120219570735878127710460759244800000000000000, 605318599864270646305688593028668852565915969770139470210920443508018286008729600000000000000, 4245606378937315243415267871583920005589168928194068627318845140213526779081523200000000000000, 23535144546398039345720924933024329810701597209294621208129862663779799974505611264000000000000, 106273674539922828473488737089881572498324912345588592243360373634897008590332100608000000000000, 399575967243967635630857982102424212381125389294872582374711862919971073671127105536000000000000, 1271835213971202817610322751099319851972049166002858114618776479621348002760845426688000000000000, 3471548290805733608494162400132948547445870202310817079027082875954622970182179487744000000000000, 8210370871248839284177309386832267380447552491202219342796712242229846999344856778670080000000000, 16968000768208909028324238213431804291975988516158377049151567159466230631847850714071040000000000, 30861430402662679520466887790542182831556037083628113640381185324361365504484928986808320000000000, 49701176429317804285678279952395438762183710991483409982759728592584917462259348841431040000000000, 71252150926813912986767393568449280617356886286308163969071931189254857757140544944865280000000000, 91363638864524112404606773768900763653238512089420892278508812157574353753513618527643238400000000, 105235861018059360144430544135012683831671633811532125534584850605536932701077851738000588800000000, 109317936961202559169949980500411467826735251649105096876284581892361022617636723012245913600000000, 102792729486162635546347140770275641363819080447049216401040116912098529594453598631939276800000000, 87798968151653145048920111248127218941749844177695829462189563856092396486690651500865126400000000, 68345199024435165743281514601545147720435048116499775154787769366673274298292518225300160512000000, 48639304379796175601831111545447164052813650211766573288609904352394622572707199137125236736000000, 31742212541086095330010851483418958305390132583427342557344653133614566578931581618810257408000000, 19050757094096317514169189836553913101516083486549589131587038861879218908892523217117249536000000, 10544228138147172367063163477729665415772273444689927855762475974532005050788724933543329792000000, 5396304039234741531579410874131453412702725374144035834668951936065311187835801676534381123993600, 2560112439070279054870874938017785835415118046654232762699560262430702632517082492688946901811200, 1128641490973823705556132961637220414125891620687733715694391929656243722739987792320352642662400, 463439512385120143912329022632966706686844884050011966057843651923662744730326013526936859443200, 177635381507759159344945151474474307121239683927036216799339678198452844477796778974721448345600, 63691202327304384560584071934983854923713351620961646478589001998012021216365311526269813260288],
   [558411992494714618363181358882535841850475986872822389493469043826585134694400000000000000, 10609827857399577748900445818768180995159043750583625400375911832705117559193600000000000000, 145885133039244194047381130008062488683436851570524849255168787699695366438912000000000000000, 1432621478189426317705696309028670217151891990877416751978536317188321568201113600000000000000, 10673836801504549159798760140331061948211435550988622098754915814681940968079360000000000000000, 62997710359978639018506464967263096504887988654457999517484361761806791730029133824000000000000, 303591229015275054627728906620950461928427662355968187250966608653177091227364884480000000000000, 1221176631029517212300114038679398166825123642362903370817051304051804779905103691776000000000000, 4168811427256829249669234474706928566647079227773070845219644703594877561060311695360000000000000, 12235289274507138871871539950303114828906309529921731833462729865712107000412036399104000000000000, 31194932017993102454012419233821127248728232718131041217509941948964372332275378316902400000000000, 69679871154648282149129670974098557263010073194359375108468897644678740371754835393904640000000000, 137330795145251943671301878703998306804446901332003548615720175877255972796108517461196800000000000, 240268874045649249612619928229108657645858563194521843966417488182724308264877539605872640000000000, 375132116492996760567877459889268430161114786923880323349542381041645597067350615523328000000000000, 525113457429497534214242422466597612940760443028594433470039673717326428181446130972124774400000000, 661799216924330439527592351173322575217631930207339722095038441064306445658170694846906368000000000, 753820417481764861044555922538998163411882032511102958456901968825978808379912502239664537600000000, 778787073385167403097090472967674729910843806470400780668926096646224651993069400711233536000000000, 732185167449238329068251187460525915062906954988264782009243927218659016771613431496599142400000000, 628400536006477012293757596206942642845479443851391833926062272407640853187296391907466280960000000, 493810891656465305218785899725942443583744341464569870321940754330541453446133864950688382976000000, 356311953711651603119177909080133182438887295629431379254152560657315108716817803955740344320000000, 236717812634206218562177772931127236339349237451985628125545526924763072665693318419343998976000000, 145177575770469204461264011905435890469895130471735755078696294104845089082686131852332236800000000, 82400142125965576125993981244184238717273896593081249866989503096232657623273875060523288598937600, 43387448304518491801412152566231618510286311625098006566292563344753296856527425085400670011392000, 21242868263925216530326672343136454798984618028967386455804040103020175495338005707294243186278400, 9692558580055375956067232072497589277593729152313169807981830952703226677226569857165504282624000, 4130116504244511418824486185453656250415054042595630981905682937749917235566921337901090970009600, 1646899376199110386623740876183531740590583282448617965720096833968480370578603438764887312957440],
   [1116823984989429236726362717765071683700951973745644778986938087653170269388800000000000000, 22336479699788584734527254355301433674019039474912895579738761753063405387776000000000000000, 323878955646934478650645188151870788273276072386236985906212045419419378122752000000000000000, 3360399279279304858949989155230904577180197716559117846107364823738650099449856000000000000000, 26504714994876910074709312543049073435742925785814696482646678460204515315417088000000000000000, 165942572078641794395700714096482838632065341738835771181361070838289816878516797440000000000000, 850100253359213832021791103899893170571103026039069006560751030176961966393283051520000000000000, 3642941143734751704673746146598719959816068237761896783967196819300843540816498524160000000000000, 13278452926297966807978036341309424704798698490258631068395573376280959130413847019520000000000000, 41706069694851338770660789566083996381752650170112445594292458043060922073692021719040000000000000, 114056744759158204233531889782315167605833373605325362775958172457733419147998958662451200000000000, 273908546936901206458373930949925790281430327731427865366382366734743803472689265796710400000000000, 581750400049187089307616182608013705477559920472294534943351143135478130754631758564556800000000000, 1099353762175311022792525465098114581580229537407118823928763642373739507307903025833574400000000000, 1858141411722251768381526533222473294457002929876493604069952395350850655002688775992115200000000000, 2822014645689526931612107444733095161086305354646262366199962767700768347600986142580670464000000000, 3866926278131773913241565163142612905006248451103848399283795752346852817715053737774415872000000000, 4798657448115084214107583523085902707883593415391039892390828124630882316195097441065762816000000000, 5411418873657425295384905675536221148323456122375852499087588535111000531170466535332380672000000000, 5563220500398900033583142981284403004034286555874864794197934726698089882228856355159015424000000000, 5229584421422618082397246558541519572055637147999620642241614384044938775579431879455727943680000000, 4507821011455568664465103676240950576614951442319203171567728671611410733102875564806881935360000000, 3572720375877969584444748307742356490259718654144206771133066971134141460600486122384963665920000000, 2610283529846383684076149014824472172929479130682179863451914774462310856408730519647247400960000000, 1762424064506123387168268120448310627183137509328674600522141685268867933718707591265417953280000000, 1102307838451945044590993983509080255106049836952865839788956337002013641296454679371490112045056000, 640119457457309483296445101886024101856674248834981363087109064878677786261940019527017434185728000, 345893569376593922023558725443926757575910452816293705672894779633163849798834077396323421650944000, 174288128423925199970635418464135367348077584009020570180232699132892920230827614176278613065728000, 82058053877223183554705621012190294346096348846435445759435383236900357574721700511237219024896000, 36170239745552754999642146416261018657349172465561203615821285537664994118091587889392567787192320],
   [2233647969978858473452725435530143367401903947491289557973876175306340538777600000000000000, 46906607369556027942507234146133010715439982897317080717451399681433151314329600000000000000, 715325762385729426123235320728528413410459739184085480941133845141855557543526400000000000000, 7819070856241825657860719780859561036204314926855550038484051374674453917702553600000000000000, 65087885265275556335687976511931278259432771129327338977970352709690871445559705600000000000000, 430868463018355110223059224240220385576585613694898854535066679052320539244740214784000000000000, 2338245521842513612702173798470421886418400963887804323905296602839942991680041385984000000000000, 10635367558916049212797430244944066854505231679928472495114528557450558083039290720256000000000000, 41228443021131074784054299266233508790165616432480917302700951609822876318433640710144000000000000, 138001730549720133831155951344460955364147453630436117413853290838178940170961875369984000000000000, 403034771912545857147955874263980484030264270407538182992919150852405728547019658876682240000000000, 1035792137381853808921551043285916526276719936225323879788930934311163477446388710679511040000000000, 2359181590594363998082403908698636193654003950755861672254797180473352845342425680193781760000000000, 4791025713657344720630490932031842638875413893760763525384353024348867281056493583613296640000000000, 8720360363909174910453290926536428871933750719294387840974072977504457311535303080793866240000000000, 14290919843447607012248298515504862977120494334118693753965933257464449205839642775781795430400000000, 21172285322182964198912392092163127278006486160384005067458241854284037892306456890963289702400000000, 28460744438234643852297611635545872675554459356335693777264429331319120698274812185370270105600000000, 34829537024358373371322199942624113998109736918288234523351907492234838981052281388844607078400000000, 38923721729792136896260327368730029714449242066744703914887521777589768906636286701622158950400000000, 39838225503809029946040355936690648916916080167635323981724668265474352349125729676252713844736000000, 37444318699974831803968898427330867420361872762487164614387288180111911003650314849938556583936000000, 32403599687409171720625462592796134766857221889661905398355234752384386592603892470466419359744000000, 25881632098132079462297939728106751768783939880308989723114711198293431199799740394763794251776000000, 19125197621615938534182174933282610716985435361626612174726859640996182633738404061017943310336000000, 13104502118141185008127064968922398448321845080455711840835736524133082866911557583035191747254681600, 8344161531551243225876280714207911530569398719237562754485232902279613431214344355054497685936537600, 4947715119701655962119433989923758389415396202542661898074919346345849087032317951214760430560870400, 2737569322838056014698624464311107405191193325296745775261847760670211163965668835328386506791321600, 1416152881042912807224614077145543895009463485707465828315178818614770157539975409060380977764761600, 686205360903104187558255190255136350220529007117146411374880346304104198354863030608837975960715264],
   [4467295939957716946905450871060286734803807894982579115947752350612681077555200000000000000, 98280510679069772831919919163326308165683773689616740550850551713478983706214400000000000000, 1572488170865116365310718706613220930650940379033867848813608827415663739299430400000000000000, 18061773851464600473777282921793523745115662409180676541234090281566026561119846400000000000000, 158242542250044453123039060955084614625435951615137354146930593875558216987416985600000000000000, 1104347085539559419739523836908250630778322949181636812287333825652489308760761696256000000000000, 6328947672217131197518739372591472764018098774181769777886508686295701218019711647744000000000000, 30453579696842129347404079516883066093252273767015858130057189804083544400545986904064000000000000, 125115270932027647717288931363390148490531349997682657471504689736069947288052631076864000000000000, 444656915102502948568202859520259444629002204800993283973003089294946197708798569742336000000000000, 1381411301135261530588290448896823458869581696093129499846810327551773756988756516185047040000000000, 3783687648219357184968311115275571275680144351127548822445334676307166444603769241531842560000000000, 9202234909713718388816580245818844701313240418736492603239356733380986183129823261868687360000000000, 19992940574026875497909764103649180519012293666483207807056424535159962881658431768740495360000000000, 39004987170046086586059891666657589920620846680864882612219154407707915434784062164948746240000000000, 68642526495287042843039673481187301659661992796119302239967994252098929155513409910230063513600000000, 109405858431580792837546982058702711506206688351310349341433507903534616425397921894774498918400000000, 158499500757431091839800439082783957510562249219357429894039319290566679386696106884649608806400000000, 209400738896543125996273451127792244539948296267056649220915988155297537971704863151484200550400000000, 253046137250437537496745276059447395222252710468434467602796328682212962317734436587324414361600000000, 280483747361186502215907663458397406340287375778663830450189099268132509148561351909827890118656000000, 285918053768764781986914279985668064624807873984965975036346985632791581792818376895969418543104000000, 268706373543207156177138429585475344241368968477929017472179294341184377175516488375797687517184000000, 233367670208487288842497363037168604572443517335461531840228489033038459610132858260337746509824000000, 187719007669707865888187500573947882009529487772331098998283767688861569424758627426554437697536000000, 140158464065490065712633265265923674965724534343310178005447081163251410656113606473270168748713574400, 97336733316920114441583348383405737236648956395670458702228396408630120633791623203526994004908441600, 63001424098776718058428683222610431114275666507074700209730543634953610202665405314706634951989657600, 38078415749489778025994829279493714300139209276300566496716930569586046611813534180216333716265369600, 21531354056391960517283903826341540502268882181308922914052228736839548684341475757701477576369766400, 11410591199698444941284792738131975487940614358983673318486491244898388558247987293536387518005510144],
   [8934591879915433893810901742120573469607615789965158231895504701225362155110400000000000000, 205495613238054979557650740068773189800975163169198639333596608128183329567539200000000000000, 3442051521737420907590649896151950929166333983084077208837743186147070770256281600000000000000, 41447323547819922404669500656648948087357796104765314450034582544964976555275059200000000000000, 381239671485205238785004313181721375058421295466576129136035886496586116769408614400000000000000, 2797516257550233811753392688519268008352517461442409528862039602891189278608172515328000000000000, 16883564752636748425724246176791297666985345971793315533028999764653954359788029607936000000000000, 85689730978277395206100539988131889137232744248362203375265725537834637574846201987072000000000000, 371935683566604038395706044343046531876211449800130894615683797019290526828470569271296000000000000, 1398859357184743715412377725217469056434822830678121810259629661295347987947546201817088000000000000, 4606810973180958745788881711188521571969868312807237359817050301687649107182251050123919360000000000, 13398848152576317038469882113292821585907483092315465131946704531136340356365644759910318080000000000, 34663523518416663917314918932786163678895676423019621681298683930037008126152328663730749440000000000, 80248641431239186273022524285431011421184075925724945827001741453914267099180546073380782080000000000, 167114771799403386856493886227349773166951726753758729424010156672645611829633499283597557760000000000, 314460910690365429459234688795370213193438008875051230556310440770491142485905189713316990156800000000, 536816406219005295277908571005347656693893852197835409399457711931569410868845345235009116569600000000, 834336240130641805063719558710348584015172040913625277909265218334703548981283456339135378227200000000, 1184442358907785789264374322862436897063900567611371382125981776334778633079601014013003667865600000000, 1540374030262928905311074471219828010566840146104709347560609692290345104713183154797389073612800000000, 1840190623069975264578818731702448593619532928365749910339575457859377170315605111509338925563904000000, 2024553902912261764969182377901889869879579983778203643606858704395216403497334755382550564175872000000, 2056201887586440938217901709696657160139432605263214269191133023447361507394012083349366962651136000000, 1932222897478092802938986896298132818422761495424507848536556473090412549996223277375408488579072000000, 1683613696873770423477487913423653116954205098544825098396274650693545719096540693007967310577664000000, 1363075593056118231082250214617837591644153561533248342415971402085615058802213594850743024056742707200, 1027431178165042582523759147981859691598156537882020728361238670086457110035121300485177265724221030400, 722390274772905088979279831436004065730524479467561232219502256627602021431826248260670055215058124800, 474655969327283980105496551574031203815396285362746867554098286988517182124085043107953806246569574400, 291976417912852556601733245977285166980068560840062401292494665813708777583560611273963031170855731200, 168432479605186829911660298033156969432174571765912332719133062540639609492047392373320258211540893696],
   [17869183759830867787621803484241146939215231579930316463791009402450724310220800000000000000, 428860410235940826902923283621787526541165557918327595130984225658817383445299200000000000000, 7505057179128964470801157463381281714470397263570732914792223949029304210292736000000000000000, 94539894878678511175044421633958494739741385212217994304430300411899298750608179200000000000000, 910911424130311536920334135614999533804728455172914432269186355972263089587355648000000000000000, 7011417880438451710817688621016516095142440360535017401225143590511639859764005961728000000000000, 44449398173922249629058889272558218834541904885419887265979156141500226818897378017280000000000000, 237317079345383471473807014006358411953962757563438926441440464452310660373415641219072000000000000, 1085205214567397780778822382724759927368461373108903232485991131829913661541904222781440000000000000, 4306465251517334266281823851840694695026426297726480916232697987614664511556995344498688000000000000, 14987215163276580269397386248395072905943846792898598367376432197028055541158020764401664000000000000, 46136196538352502277966522048854345426773713782941840693777419357469781291535913822799790080000000000, 126528242214046532275685317761191955479999308414478280830947879059835906348885860254377574400000000000, 311016170619188830699927419217032883171479093503960438406351944799764879080518377185298350080000000000, 688780109638782782570272624123232398575473537972889233082031300158323328100391673027310387200000000000, 1380508139913231660348696847533341791265519681782375721988756159817667376470321752904550894796800000000, 2514101523782920491263350723174778553532834596143816392654977409165398333091920783559505215488000000000, 4174928520007030492672616886377359376571655223180432494198552948886730127313729272618037752627200000000, 6341950400776671953694901102032629699759110994677740467445455807299954707552108200699640152064000000000, 8838245427600542446339310954793987343814521038162652154484210645866695146006897467491732999372800000000, 11330258738122365915746573851055192153466075333168460841289827595722225458256038263226064751820800000000, 13394378501099734627159415912225961921081870444865631988546311029369535790828695180501844253212672000000, 14636063954363666335984952138912807809610705765462394943228142579833985129997490594592483086172160000000, 14814875548071966746102477844024664911627266235363085475842794412247713289366756476656916755382272000000, 13920299478939432138872904619048851927432899418910482937121918537621065860861247186658955393761280000000, 12165774289495036710575480094887778858758894330065809768310423229780364144905938128252361773392540467200, 9908307843332158402659737107911540160237874796283842534779255362640577859078582128373342971711455232000, 7533972305343708679348412264645387194072009584276890160793320699054482222866737176830806514325048524800, 5357730744219231129887340474337014275363720470530443615502382247843627792147647192499582018210758656000, 3569531232693702379231523817085610108721516785901859538293247552984879449890797264458789034059313971200, 2231676400305621246239105398880832556882871085359045546958536966075943155157859162061397356810600448000],
   [35738367519661735575243606968482293878430463159860632927582018804901448620441600000000000000, 893459187991543389381090174212057346960761578996515823189550470122536215511040000000000000000, 16305630180845666856204895679370046582033898816686413773209296079736285933076480000000000000000, 214455023428747956323388894315732987085776133447469256338358489231356539950858240000000000000000, 2160050820512478683181953585710977594934460797076970658211941103855118358539141120000000000000000, 17402262050232264156188425577329187867753075562132958058239082492705691753615301017600000000000000, 115621521202072331928045098149569422147211953301980997698070319750061196593054141644800000000000000, 647814190713612474148775418758811723290666132274166658816823477726913416472807499366400000000000000, 3112945544502219497630364699261574892614183538676326150935577067008089923685528161484800000000000000, 12999324996963425850238067044631760881246385582128267867371537704120480715001552279961600000000000000, 47673156658587562394090853623729248153354161952026750724840998779664652758018592906149888000000000000, 154870880793247318234822044694035771265443531151069004458385979448264876996067917735919616000000000000, 448868506455530645864139311540761008574473941304590357429299626947488411578228480285868032000000000000, 1167753610002997989725037066711768269406488697633857286143168197692848743985959830684696576000000000000, 2741067687841324982259663818417452760041906396935821091095285428921613387516283589805211648000000000000, 5831519344810044379807575820290082308557810461670521028075240075829595105806919312656102850560000000000, 11289036737692971510459264197548488012438985614234190192233906209157492965481062949601966817280000000000, 19956015868970569153529617830640036787920487071354892344593400941479814938894240536114904432640000000000, 32315132536398349965441617911250575280289788646308972371569873655622209318684629752647809761280000000000, 48072842586898290399353221107096290851046417012952400041908074159447124944007897955051723816960000000000, 65871572360451005317122961152518986391358985706109868980117707720394062096733241625983984022323200000000, 83340760158535006095720375882626961156264142943856844280631714799056198643312525507069334677094400000000, 97580673000196178871692556239002717014367969790997601096566861278639679305117200473140935576780800000000, 105960370689820706130595242998307601039027113169644208769934913124529549996129718895415130482278400000000, 106923431818039094799598017921574187300655066218765297994308307582315935117343990354051173921587200000000, 100458355222043816373444464334027359331550918640353169616466612923652719556013274092900579448968970240000, 88040074837932990353262410789473800831765318938670022172327369396860168019797313136717572334126366720000, 72097684425393712994145383797345215720188955618315382866443941104019352466788792303544660179822837760000, 55264433809204207152794124078946875085924538916741029763011043079216645969778842084043117959021854720000, 39715929612802791817173764358578028584477866513784246277945381730960716401919110819343471568842915840000, 26801902894456554166543825481961981627273891138998893511793195982108385205554331994480176061907520716800],
   [71476735039323471150487213936964587756860926319721265855164037609802897240883200000000000000, 1858395111022410249912667562361079281678384084312752912234264977854875328262963200000000000000, 35309507109425794748340683684860506351889297601942305332451034579242631236996300800000000000000, 484008682248503291755032529574929981806014699292121425141901900899091974383153971200000000000000, 5086633907214006010705405859022536336096145948106706137775431496052999870714426163200000000000000, 42807792741514322689759424324009431012348027098822233009452286632157755187033096060928000000000000, 297455039003436324726427234121873153249358927261466229755677011889121635306887706574848000000000000, 1745125941104594009785953023627242502586891471972642131087588858553992566088222587748352000000000000, 8791886404511070699740718868054438447944304146696326122929138450101425901636840658567168000000000000, 38540514216966043987651700737289192341387037445476148822673094438404794932068559332835328000000000000, 148565779567239766433198076836216878157089289390530262219219970725635136440301582133000929280000000000, 507964525313512176928997485086408430402796346830265301694330384283110808484570376317886791680000000000, 1551596584112623095008953767995769450296379684872295542649625343374732466510945822580639006720000000000, 4259797994695930345025271721810893870723990917727977850122380157193762076060923901793670266880000000000, 10566231636757948741924859152958565103895776618743958606256193519304053458203248861891558113280000000000, 23786419117277947177148870954131492328610283535739573385848468616168442154152790581189716790476800000000, 48790227185568320214242285005492969362696095693460057545557807691421608271033007325517250874572800000000, 91507022891379208261394715513698349653969518127353205120740957562529313235914598321089785574195200000000, 157419547291833535505413653650243672799373736647597661039211881620877522890316581346449990405324800000000, 249103997028421393135880573413517688623276890270398597360523675558818069900882348111859083431116800000000, 363537159698628628498432647862683976038543557808916390535137642496269019683446334770345586502664192000000, 490459064029829481823127841139299020868579703429908122028116767751927598899192795511033669208768512000000, 613068064424184751408718882723922803951130199094973651489228360173434429338222566727590837452013568000000, 711493847390176482946565385936103053243811303587901628647117581795223653865113382914765501121953792000000, 768144382657590605784742636281842943094766578148398400569896214968276276841081736130335929157025792000000, 772916518450061961519066352187198103233178669342640101037972564993183987050131217502070086538192171827200, 726125078875081051093776044129937415314875229611617755775240167955567201877416070854945618178990093107200, 637995820201496815764715074555922754919392566182600291239555952805346949294278395561279212843000712396800, 525123528650916077666634589938425734210359884974895258239639273314888882580967702474062054776305300275200, 405533181252139438246061709352080331997928191462128467502603989199133712681510444913159376672335803187200, 294288499246047371187039726219537464608803904205615565813553170067615225781094430970780985713271985143808],
   [142953470078646942300974427873929175513721852639442531710328075219605794481766400000000000000, 3859743692123467442126309552596087738870490021264948356178858030929356451007692800000000000000, 76229937919438481981994613663772732842692177919982730034532446110854789907401932800000000000000, 1087268355050668981405636254802136826663489980712440035555827758101516771379694796800000000000000, 11901807815250839130539550907011219931301550826179694632630487368397285134611723059200000000000000, 104439807732752863351536277701390169733714585363714551157139786877457940494161513807872000000000000, 757529666670128878685912428421474283422980459768848932389432249837479338224777175236608000000000000, 4644365213614384581797541320719669698489420210194453677055401066803073419031970020589568000000000000, 24479374893766602073760097608279623299978075528217136759621047691285432015916604481077248000000000000, 112398928501155809412654902233448680089177650413174924270822757565288437455484464064888832000000000000, 454367142858692852743569314668581032304706564365883436218505123919249610573238155011717857280000000000, 1631135729311348879731032342297221849053823129433371148495344717056484472424581868785730846720000000000, 5237642454170380998059321361345988071158830735310595852319156030857287540226121314877329899520000000000, 15135021200964956769223325950383244921879673247681270134196398781221391462208147135519858360320000000000, 39563154686811403722530104767871123712024803747978442185403869450963648483863081924649738567680000000000, 93976096441009212282396934994052630381637372309691105463839374868180486011513166235096111592243200000000, 203647140567457465372530049637850845413216064989820284516811055257711215801903393575963783384268800000000, 404010900741296291540501011485387930682719168764046302259385642379090782257843422679568426519756800000000, 736072389136838389968870587976575858540807241767361779763808220526795863943064283049366454586572800000000, 1235057838001519721840295278504521289443752777644241393430603843598468202347998398885188630426419200000000, 1913421554797743694450478532902674088236893589825704091233080824358889481672291638323793177757089792000000, 2743575823717480114113191781337360763124170963991341883022098407434838788597445945243270293537947648000000, 3648855208605117161305235522968015473947791155709376475171685710463321634498174633178705273173311488000000, 4510413832303553006275621924999175143916057643362975777922493641696297262874102473834964833731084288000000, 5191935699396308331180932189210331486453503278179250701179723313789794667093903563832228606589796352000000, 5575488205303767992373805330576882137094983142160609287027200908898587466403126036991230332531431492812800, 5595331124560573713112236730977216350501845756054693002899099428250670749252357407268849238643060192051200, 5256213799258905898418188926454798747298008971994630695272356968351653805768693682594085256319017890611200, 4629246890042393946249106491942095562548415756642673701230323524627894493212544344161651461826047849267200, 3828226459815291050095782083486450463563042783964685275413044994634119790331517049134186492796974451916800, 2976949732058441040108001342825261426302493711488388224697376854653039594994541184042339427870759408631808],
   [285906940157293884601948855747858351027443705278885063420656150439211588963532800000000000000, 8005394324404228768854567960940033828768423747808781775778372212297924490978918400000000000000, 164110583650286689761518643199270693489752686830080026403456630352107452065067827200000000000000, 2431860898102351272672043200578894720872541169612134374997563292046947284259595878400000000000000, 27683543062048090219228968738704074761417739144783635023061142040372033770304097484800000000000000, 252876673009221942220094566938393789303870485697427619897881220623496114675119508422656000000000000, 1911237399691408080186712258997116984247056301109578371648754505365997283880711447642112000000000000, 12222573130850458957013601123861128575992464163902766624315433637841592763152027556511744000000000000, 67269320135726055261030333400911616808677063957101550453975488496883362600943820296159232000000000000, 322870154310712957143603055917507231005175832132813893335544053190738819167779616798539776000000000000, 1365836859874936413819260528097631514677034511570062183353031001198031343529638961475611525120000000000, 5136803146534025576366192311370440231072372280611282965271529863346577857287313730799046492160000000000, 17299784321768161311373655397313375330713081355448080364230724519386041355943841298341408276480000000000, 52491141052719918513667867674996919772679311335014634820026159673570801445744801245063974748160000000000, 144241966578428177302852992706333887942404242609398309592502201983293733752324950495439272017920000000000, 360592965901918462266026543125418076767395989825273528423124431789008131574293940578063633455513600000000, 823338882251779539659635250175914606968441244573976470175483536825347680000345354280016347870003200000000, 1723031268775905047630745212046042603842439246951468299653329696928074870964245479595739273651814400000000, 3315244683632033430740884649786029605119964650595169921737931563958401406205440465061987898045235200000000, 5881205321210552903968096057600859678306775918128193605706264864603471117021462555725578230143385600000000, 9643936212037817959670211137891491243489307509087046071138720147398138780911396057496478660341792768000000, 14651949250133778475741916564558214946383359111814242527878685634130211539029008600298671691890950144000000, 20669380170410491677579595031009091485243736612583314010007984362554249561007404398778497501560307712000000, 27128310447605086553804227982899782921139644200760147186659419998257213500020831770998312568560287744000000, 33189302077108496829430730922782385724243395262753716787000176582091838636680953539111851004094578688000000, 37916070744474412035809010098152155756621196405885051516295635658073494447984698247368888539902885914214400, 40516124129992532047989064005824264865405156340416770300646374732825785902929595597945190345550842350796800, 40560821782436076854754248865730168601598710393060652705407999345182141192619337106342487903345122580889600, 38099980761658874851090347863871609404052481923499194439198283527218660102484263294891839510950691261644800, 33629502219381911610452948543759265579696810387466450867318412750101314553415952545676145687207841523302400, 27932441555432165601487801165807303656133960547546912215833067925268055847476910233769671404126449206034432],
   [571813880314587769203897711495716702054887410557770126841312300878423177927065600000000000000, 16582602529123045306913033633375784359591734906175333678398056725474272159884902400000000000000, 352380303743864712771901964709235417641324366756225840665958705416328283397554176000000000000000, 5417444120694892662627894126725905551476622061986891649767765143008414302011287142400000000000000, 64038930518739492354034525311196634736801481048560665123085120434771872159390236672000000000000000, 607986751293007502950022977629757099071304339136314848069230532523550494753132501794816000000000000, 4780454508928833605977208172569734695107277109785997918550912502064515982287439921152000000000000000, 31834813972746336013367112359555069510762847265322508512253907484982143888768585888169984000000000000, 182627817769689804149426988823255098091529964178510064308274898904587508522477220391813120000000000000, 914580062831545700667843216897102728600591488376267949234691692314358166416126061666369536000000000000, 4040901130695758652893530229562220818234484331824491912747433966643183731005484785786578534400000000000, 15889366701736352408035915611721293514128218198380233865974275400472684153997811383210354933760000000000, 56007142689979244540220916539418272775382041530820744381746430352764345882479982385165657702400000000000, 178048191190101462583604230934905314490961033722671187554533308511540502701249841155045861621760000000000, 513163162908883420644764262905156071329760462511722976211696985799992261747444155689923824844800000000000, 1346973749260477855428750954743070427429653272884111301225979542582504719351169977084282603674009600000000, 3232697507373687323915446515930622210893672723568987866345697288047016603159918698423005856399360000000000, 7118521422623422809283435704754026759375269831953572704104252981904826762397610391138469054670438400000000, 14427312070427679715073525130844433659805957001627568686460469726341581624700354636062389585313792000000000, 26987829172612818697390423726571330524532598108333501951912481827097609917689544203834147913439641600000000, 46713241190846111169920168223659509557546514968299947739239489831453163048876519689613564308944322560000000, 74991026375325414907772578687595832424723783919696982223073388731824120380121428158025685583825731584000000, 111893220880608054807432007790256915930920237573184470275927570859743241434540530270143511699558236160000000, 155483397056790082331060328115323160753348760161255358621356241787257461961433865309312398132441513984000000, 201582834717775206729233534605190030080081514010369464017132534713288111110678465087006529599695749120000000, 244268410953615583039375575763855453806956119416311220737562752593097677384575344580552660606624746333798400, 277101402250242702510184525893030656021250874531627333840275039021734518623595431100735608654007873044480000, 294744367352374992305729274861213694111717408045861378444794283778217491864022086003990980179571963959705600, 294397743014482706850836788935147360225421437532564870884983899520758595786359511796289318135836545384448000, 276519272266732771610150584552474439432131004265531096590577132804954313605676581915389146972922153690726400, 244576253816491328437139490446074458285299346249993727175704220607105507403752486683616038750692175815639040],
   [1143627760629175538407795422991433404109774821115540253682624601756846355854131200000000000000, 34308832818875266152233862689743002123293244633466207610478738052705390675623936000000000000000, 754794322015255855349144979174346046712451381936256567430532237159518594863726592000000000000000, 12023339856748065493793955880383269855207432619328046533716659979803644687879766016000000000000000, 147383121604817282219740622145649327565640380446563390959592107843743979366774734848000000000000000, 1452243183536328001393989948815768585573704407122400079335204910354996156377560084643840000000000000, 11861334530850078953573940583016148339968463227308665393251604765270279490844116301905920000000000000, 82124386262019815085036487008256457159017570953397267767117930817746550894996506814709760000000000000, 490271767819659943845711037443657562479094352619936142777944198066924265464496878696529920000000000000, 2557374777350213298182152758816288638728255985027520159510062694951577000824230817237565440000000000000, 11780491626139108775041988483417346109574184907025757947513631203526482100379346690548904755200000000000, 48341571827772059317741842952858296095377572859994758303253885942187477808746020128585836134400000000000, 177995414549003085973703537597245378345194166926861234401274815441129438086885877309351185612800000000000, 591672329315677964572502148253670380827178858681750244340972855441142428162797170770342995558400000000000, 1784877171023698222896366091425071744569066170243491279250941501188784675078191557961663591219200000000000, 4908566267681770415968004745175656178100412395281937928639731947413528951610140330850526957666304000000000, 12354867654589520022208718361647014270077473090475751003372209882993858431916341345913331318259712000000000, 28561112729738322567378255553183840867887717129102898916347080230250043814268184700441319362789376000000000, 60829792103161545508905668703534655925084126039510800438020940931837465684832691238901280105562112000000000, 119694629899739375676002280476248773702931402912710606832606218825702166822034596389461036592267264000000000, 218146430979881785006482695370432261630326706065883581003719488035779676631491117641474801730353889280000000, 369094988353746031760050093137248630249322551763429257541462115916680693901973577318003573286460456960000000, 580984930016334461753023169791035494237554146442092495434500161814544397429659648051991401797590712320000000, 852470688131706057731084805489641411049433891089023276249947750569756463543266381737321531781477826560000000, 1168085241251509983942252797847545182949521771113672979887809364442440476057061196181450088306840698880000000, 1497244713436834266530573719122412739734724125580676395968428501588026927993128573195513340771051992252416000, 1798183899263875570995415668740535449302085724156995232388871064111136796619569476294553660614030695333888000, 2026569818059141292687067433643639866447554468692243276411158537215074598100709925904319660013869265321984000, 2146379051594833693831397837023641445241371823539754945606151588995323070076943418601805913404134326796288000, 2139302275130532033253821216117721878705269921631393881566143166969167450550064019590251748591691425120256000, 2009268199882255308360069815081852718463775588133190271545845304335442367610189003080303985267821104563486720],
   [2287255521258351076815590845982866808219549642231080507365249203513692711708262400000000000000, 70904921159008883381283316225468871054806038909163495728322725308924474062956134400000000000000, 1613086956367452096924195444129416816496837385183469527819342000778031784932252057600000000000000, 26591315015771637070297390343334867447526009203128232106335697622105259008999188070400000000000000, 337585100073221407473751623032777435348716298350937132315782442678240794010389472870400000000000000, 3447778385626194441010675023073905365968594128584196395903611175857521544442104120344576000000000000, 29211230938244026301032589455314629115293522666175597267939798861429732325755809804845056000000000000, 209973513437494862470553144175468275795877641505935443213892902003142312468205239097360384000000000000, 1302484975544003013507436149610627413434384713440691082233852234076346672120720238571421696000000000000, 7065587399932602772157749893250666412468546208301810997530239173114859508696257893945573376000000000000, 33877916576018812575592208805566682719880725694183235974735067499539676087891148866828013404160000000000, 144830790275750881788265952133703476446058641964652726085123516621032935877049509569385526722560000000000, 556069064753731711393263707811707145778509605764283331849856909604543516145643891323867852963840000000000, 1929205919654517070765116057280559718158145187247474040281750113714100309663539911771720473640960000000000, 6079732742657211552011575469228418975732665711716763954121928324573059834377614520999248826204160000000000, 17482916442989039896376004301872578001477257015183114170682934812172174609495090202283384415820185600000000, 46056017009623006711806197587716115114770835220554994833850220531603680639603239725159379445062041600000000, 111537015982067794481246694956862532874637751263933270493162865118810502875099708711918968376813158400000000, 249093125514222276685011398246481217739663195030162291619326210760774499095221325361478468292417945600000000, 514429065698550247518621718083454728624205458110613315048585986590342409935242034421686201583507865600000000, 984929019035467755777757737038386611641500450703246921251441751791289867634906226602443523709388980224000000, 1752252902637498820295515100911283805517934007808944412092210025620008608288717076008130991055442018304000000, 2902785994459557485221231444747700910088351457279179351551200058963724266015300407636277545521586896896000000, 4486454742910723590574586671876719938245524511669272452578927586135905787342557503087956252786178392064000000, 6481049949454767819914294047021746011547728590128994605654347553520846706839694065133478885199366324224000000, 8765441370041452969447820528730545608319142308792623055824151951680163059105955370351374269705156561364582400, 11116731757192879193391831932349869883776359459350640555478219801654309674452962764893512981849129288623718400, 13240551443472502128273887586647669297544620284195215215265769662865485854416354202150794940142803784145305600, 14831276646206938232007516668730478638832642009159435579152767742804544434132594678994984044909727972746854400, 15645299944103438729457919933188159086658265425899020537305195831888163168699365163652774558493384819238502400, 15562757281612398565132556534731795519545628598245758952259273622677883065007747819494520804414302666176331776]]

theorem row0_ok : checkRow0 esTable (Nat.factorial 60) 30 = true := by decide +kernel

theorem psTable_ok : checkB psTable 128 (Nat.factorial 60) 31 30 = true := by decide +kernel

theorem esTable_ok : checkTable esTable psTable (Nat.factorial 60) 31 30 = true := by
  decide +kernel

theorem moments_ok : checkMom esTable moments (Nat.factorial 60) 31 30 = true := by
  decide +kernel

theorem moments_spec {d : ℕ} [NeZero d] (hd : d = 128) (j : ℕ) (hj : j < moments.length) :
    momentSum d 31 j = ((moments[j] : ℕ) : ℝ) := by
  have hlen : moments.length = 31 := by decide
  have h := momentSum_eq (d := d) esTable psTable moments (Nat.factorial 60) 31 30
    (Nat.factorial_pos 60) (by omega) row0_ok (hd ▸ psTable_ok) esTable_ok moments_ok j
    (by omega)
  rw [h, List.getD_eq_getElem moments 0 hj]

theorem cover0_head : cover0.head? = some 0 := by decide +kernel

theorem cover0_last : 961 * cover0Den ∈ cover0.tail := by decide +kernel

theorem cover1_head : cover1.head? = some cover1Lo := by decide +kernel

theorem cover1_last : 961 * cover1Den ∈ cover1.tail := by decide +kernel

theorem dual_lengths : dualNeg.length = dualPos.length ∧
    (addConst dualDen dualNeg).length = dualPos.length ∧ dualPos.length = moments.length := by
  decide +kernel

/-- `Q ≥ 0` on `[0, 31²]`. -/
theorem dual_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 961) : pev dualNeg x ≤ pev dualPos x := by
  refine pev_le_of_checkCover' (D := cover0Den) (by decide) dual_lengths.1 cover0 cover0_ok
    0 (961 * cover0Den) cover0_head cover0_last ?_ ?_
  · have : (0 : ℝ) ≤ (cover0Den : ℝ) := Nat.cast_nonneg _
    push_cast
    positivity
  · push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem cover1Lo_eq : (cover1Lo : ℝ) = cover1Den * innerRadius ^ 2 := by
  unfold cover1Lo cover1Den innerRadius
  norm_num

/-- `Q ≥ 1` on `[(13 - 351·2^-48)², 31²]`. -/
theorem dual_ge_one {x : ℝ} (h0 : innerRadius ^ 2 ≤ x) (h1 : x ≤ 961) :
    pev dualNeg x + dualDen ≤ pev dualPos x := by
  rw [← pev_addConst]
  refine pev_le_of_checkCover' (D := cover1Den) (by decide) dual_lengths.2.1 cover1 cover1_ok
    cover1Lo (961 * cover1Den) cover1_head cover1_last ?_ ?_
  · rw [cover1Lo_eq]
    exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  · push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem dual_numeric : 25 * (128 * dotN dualPos moments) ≤
    2 * dualDen * (13 * (Nat.choose 128 31 * 2 ^ 31)) + 25 * (128 * dotN dualNeg moments) := by
  decide +kernel

theorem dual_numeric' {d : ℕ} (hd : d = 128) : 25 * (d * dotN dualPos moments) ≤
    2 * dualDen * (13 * (d.choose 31 * 2 ^ 31)) + 25 * (d * dotN dualNeg moments) := by
  subst hd
  exact dual_numeric

theorem alpha_arith {d m X Y S P N : ℕ} (hm : 0 < m) (h1 : 2 * m * X + d * N ≤ d * P)
    (h2 : X + Y = S) (hnum : 25 * (d * P) ≤ 2 * m * (13 * S) + 25 * (d * N)) :
    12 * S ≤ 25 * Y := by
  have h3 : 2 * m * (25 * X) ≤ 2 * m * (13 * S) := by nlinarith
  have h4 : 25 * X ≤ 13 * S := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

/-- **The acceptance rate.** At least `12/25` of the signed 31-subsets of 128 positions have
operator norm below `13 - 351·2^-48`: `|I| ≥ (12/25)·|shell|`. The certified value is
`0.48027`. -/
theorem alpha {d : ℕ} [NeZero d] (hd : d = 128) : 12 * #(shell d 31) ≤ 25 * #(innerSet d) := by
  have hr : (0 : ℝ) ≤ innerRadius := by
    unfold innerRadius
    norm_num
  have h := card_inner_ge (d := d) (e := 7) (by rw [hd]; norm_num) (by norm_num) 31 hr dualPos
    dualNeg moments dualDen dual_lengths.2.2.le (dual_lengths.1.trans dual_lengths.2.2).le
    (fun x h0 h1 => dual_nonneg h0 (by norm_num at h1; exact h1))
    (fun x h0 h1 => dual_ge_one h0 (by norm_num at h1; exact h1)) (moments_spec hd)
  obtain ⟨h1, h2⟩ := h
  have hden : 0 < dualDen := by decide
  rw [card_shell] at h2
  have h5 := alpha_arith hden h1 h2 (dual_numeric' hd)
  rw [card_shell]
  unfold innerSet
  exact h5

end Alpha

/-! ## 8. The annulus and the factors `g_8`, `g_7`, `g_5`

The annulus `O \ I` is reduced here to one frequency. The one-frequency mass bound itself
(`annulus.md`, the Fourier bound `β ≤ 6.825·10^-6`) is the hypothesis `AnnulusOne`; Lean does
not prove it. -/

section Annulus

variable {d : ℕ} [NeZero d]

open Classical in
/-- The signed 31-subsets whose value at the `k`-th odd root has modulus in
`[13 - 351·2^-48, 13]`. -/
noncomputable def band (d : ℕ) [NeZero d] (k : ℕ) : Finset (Fin d → ℤ) :=
  {c ∈ shell d 31 | innerRadius ≤ ‖eval c (oddRoot d k)‖ ∧ ‖eval c (oddRoot d k)‖ ≤ 13}

open Classical in
/-- Every odd root sees the same band mass. -/
theorem card_band {e : ℕ} (hd : d = 2 ^ e) (k : ℕ) : #(band d k) = #(band d 0) := by
  unfold band
  rw [card_filter, card_filter, oddRoot_eq_pow]
  refine sum_shell_eval_pow 31 (2 * k + 1) ?_ (oddRoot_pow 0)
    fun y : ℝ => if innerRadius ≤ y ∧ y ≤ 13 then 1 else 0
  have hk := coprime_odd_two_pow e k
  rwa [← hd] at hk

open Classical in
/-- **Annulus, reduction to one frequency** (`annulus.md`, union bound over the 64 conjugate
pairs): `|O \ I| ≤ (d/2)·|band|`. -/
theorem card_annulus_le {e : ℕ} (hd : d = 2 ^ e) (he : e ≠ 0) :
    2 * #(outerSet d \ innerSet d) ≤ d * #(band d 0) := by
  have hev : Even d := by
    rw [hd]
    exact (Nat.even_pow' he).2 even_two
  have hbs (k : ℕ) : band d k ⊆ shell d 31 := filter_subset _ _
  have hA : ∀ c ∈ outerSet d \ innerSet d, 2 ≤ ∑ k : Fin d, if c ∈ band d k then 1 else 0 := by
    intro c hc
    rw [mem_sdiff, outerSet, outer, mem_level, innerSet, inner, mem_level] at hc
    obtain ⟨⟨hcs, hle⟩, hcn⟩ := hc
    have hns : ¬ Spectral (· < innerRadius) c := fun h => hcn ⟨hcs, h⟩
    unfold Spectral at hns
    push Not at hns
    obtain ⟨ω, hω, hlarge⟩ := hns
    have hω' : (starRingEnd ℂ) ω ^ d = -1 := by
      rw [← map_pow, hω]
      simp
    obtain ⟨k1, hk1, hr1⟩ := exists_oddRoot hω
    obtain ⟨k2, hk2, hr2⟩ := exists_oddRoot hω'
    have hne : (⟨k1, hk1⟩ : Fin d) ≠ ⟨k2, hk2⟩ := by
      intro h
      have hk : k1 = k2 := congrArg Fin.val h
      rw [hk, hr2] at hr1
      exact conj_ne_self hev hω hr1
    have b1 : c ∈ band d k1 := by
      refine mem_filter.2 ⟨mem_shell.2 hcs, ?_, hle _ (oddRoot_pow k1)⟩
      rw [hr1]
      exact hlarge
    have b2 : c ∈ band d k2 := by
      refine mem_filter.2 ⟨mem_shell.2 hcs, ?_, hle _ (oddRoot_pow k2)⟩
      rw [hr2, eval_conj, Complex.norm_conj]
      exact hlarge
    have hsub : ({⟨k1, hk1⟩, ⟨k2, hk2⟩} : Finset (Fin d)) ⊆ univ := subset_univ _
    have hsum := sum_le_sum_of_subset (f := fun k : Fin d => if c ∈ band d k then 1 else 0) hsub
    rw [sum_pair hne] at hsum
    simp only [b1, b2, ↓reduceIte] at hsum
    exact hsum
  have hsw (k : Fin d) : (∑ c ∈ shell d 31, if c ∈ band d k then 1 else 0) = #(band d 0) := by
    rw [sum_ite_mem, inter_eq_right.2 (hbs k), sum_const, smul_eq_mul, mul_one, card_band hd]
  have hsub : outerSet d \ innerSet d ⊆ shell d 31 := fun c hc =>
    mem_shell.2 (mem_level.1 (mem_sdiff.1 hc).1).1
  calc 2 * #(outerSet d \ innerSet d)
      = ∑ _c ∈ outerSet d \ innerSet d, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ outerSet d \ innerSet d, ∑ k : Fin d, if c ∈ band d k then 1 else 0 :=
        sum_le_sum hA
    _ ≤ ∑ c ∈ shell d 31, ∑ k : Fin d, if c ∈ band d k then 1 else 0 :=
        sum_le_sum_of_subset hsub
    _ = ∑ k : Fin d, ∑ c ∈ shell d 31, if c ∈ band d k then 1 else 0 := sum_comm
    _ = d * #(band d 0) := by
        rw [sum_congr rfl fun k _ => hsw k]
        simp

/-- **Open premise (one frequency).** `Pr[13 - 351·2^-48 ≤ |c(ζ)| ≤ 13] ≤ 6.825·10^-6` over the
shell: the bound `β` of `annulus.md`. Not proved in Lean. -/
def AnnulusOne (d : ℕ) [NeZero d] : Prop := 10 ^ 9 * #(band d 0) ≤ 6825 * #(shell d 31)

/-- The annulus mass bound `|O \ I| ≤ 64β·|shell|` with `64β = 0.0004368`, so that
`64β/(12/25) = 0.00091`. -/
def AnnulusBound (d : ℕ) [NeZero d] : Prop :=
  2500000 * #(outerSet d \ innerSet d) ≤ 1092 * #(shell d 31)

theorem annulusBound_of_one (hd : d = 128) (h : AnnulusOne d) : AnnulusBound d := by
  have h2 := card_annulus_le (d := d) (e := 7) (by rw [hd]; norm_num) (by norm_num)
  unfold AnnulusOne at h
  unfold AnnulusBound
  generalize #(outerSet d \ innerSet d) = X at h2 ⊢
  generalize #(band d 0) = B at h h2
  generalize #(shell d 31) = S at h ⊢
  subst hd
  omega

theorem card_accepted_le {A : Finset (Fin d → ℤ)} (hA : Sandwich A) :
    #A ≤ #(innerSet d) + #(outerSet d \ innerSet d) := by
  refine (card_le_card fun c hc => ?_).trans (card_union_le _ _)
  by_cases h : c ∈ innerSet d
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.2 ⟨hA.subset_outer hc, h⟩)

/-- **The inner set fills the accepted set up to `0.00091`**: `|I| ≥ (1 - 0.00091)·|A|`, from
the sandwich, the acceptance rate and the annulus bound. -/
theorem inner_ratio (hd : d = 128) {A : Finset (Fin d → ℤ)} (hA : Sandwich A)
    (hann : AnnulusBound d) : 99909 * #A ≤ 100000 * #(innerSet d) := by
  have h1 := card_accepted_le hA
  have h2 := alpha hd
  unfold AnnulusBound at hann
  omega

/-- `k` independent accepted masks all lie in `I` with probability at least
`(1 - 0.00091)^k`. -/
theorem inner_ratio_pow (hd : d = 128) {A : Finset (Fin d → ℤ)} (hA : Sandwich A)
    (hann : AnnulusBound d) (k : ℕ) :
    99909 ^ k * #A ^ k ≤ 100000 ^ k * #(innerSet d) ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (inner_ratio hd hA hann) k

/-- The accepted set has at least `(12/25)·C(128, 31)·2^31` elements. -/
theorem accFloor_le (hd : d = 128) {A : Finset (Fin d → ℤ)} (hA : Sandwich A) :
    accFloor ≤ #A := by
  have h1 := card_le_card hA.inner_subset
  have h2 := alpha hd
  have h4 : 25 * accFloor = 12 * (d.choose 31 * 2 ^ 31) := by
    subst hd
    exact accFloor_eq
  rw [← card_shell] at h4
  omega

end Annulus

section PoolBounds

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Pool run-out, L4.** 172 uniform independent 130-bit candidates of which at least
`accFloor` words are accepted: fewer than 8 are accepted with probability at most `2^-79`. -/
theorem pool_runout_L4 (hΩ : Fintype.card Ω = 2 ^ 130) (Acc : Finset Ω) (h : accFloor ≤ #Acc) :
    #(poolFail Acc 172 8) * 2 ^ 79 ≤ Fintype.card Ω ^ 172 := by
  have h1 := card_poolFail_le Acc 172 8 accFloor h
  rw [hΩ] at h1 ⊢
  exact (Nat.mul_le_mul_right _ h1).trans failNum_L4

/-- **Pool run-out, L5.** 165 candidates, 7 masks. -/
theorem pool_runout_L5 (hΩ : Fintype.card Ω = 2 ^ 130) (Acc : Finset Ω) (h : accFloor ≤ #Acc) :
    #(poolFail Acc 165 7) * 2 ^ 79 ≤ Fintype.card Ω ^ 165 := by
  have h1 := card_poolFail_le Acc 165 7 accFloor h
  rw [hΩ] at h1 ⊢
  exact (Nat.mul_le_mul_right _ h1).trans failNum_L5

/-- **Pool run-out, T.** 151 candidates, 5 masks. -/
theorem pool_runout_T (hΩ : Fintype.card Ω = 2 ^ 130) (Acc : Finset Ω) (h : accFloor ≤ #Acc) :
    #(poolFail Acc 151 5) * 2 ^ 79 ≤ Fintype.card Ω ^ 151 := by
  have h1 := card_poolFail_le Acc 151 5 accFloor h
  rw [hΩ] at h1 ⊢
  exact (Nat.mul_le_mul_right _ h1).trans failNum_T

end PoolBounds

end AkitaFilter

#print axioms AkitaFilter.sum_sq_linear
#print axioms AkitaFilter.sum_mul_eq_zero
#print axioms AkitaFilter.card_mul_sum_sq
#print axioms AkitaFilter.sum_coord_eq_zero
#print axioms AkitaFilter.level_invariant
#print axioms AkitaFilter.innerSet_second_moment
#print axioms AkitaFilter.innerSet_mean
#print axioms AkitaFilter.innerSet_cross
#print axioms AkitaFilter.innerSet_diag
#print axioms AkitaFilter.card_shell
#print axioms AkitaFilter.card_poolFail_le
#print axioms AkitaFilter.momentSum_eq
#print axioms AkitaFilter.moments_spec
#print axioms AkitaFilter.alpha
#print axioms AkitaFilter.card_annulus_le
#print axioms AkitaFilter.annulusBound_of_one
#print axioms AkitaFilter.inner_ratio
#print axioms AkitaFilter.inner_ratio_pow
#print axioms AkitaFilter.accFloor_le
#print axioms AkitaFilter.pool_runout_L4
#print axioms AkitaFilter.pool_runout_L5
#print axioms AkitaFilter.pool_runout_T
