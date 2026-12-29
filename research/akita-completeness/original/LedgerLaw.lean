import RetainedLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Retained

structure Policy where
  cap : ℕ → OutputTest
  nonneg : ∀ n u p x, 0 ≤ cap n u p x

def full (r : Query) (n : ℕ) (G : OutputTest) : OutputTest :=
  fun u p x => density (admission n x) * freshStep r n G u p x

def failure (n : ℕ) : OutputTest :=
  fun _ _ x => miss (admission n x)

def UnitCost (G : OutputTest) : Prop :=
  ∀ u p x, G u p x ∈ Set.Icc (0:ℝ) 1

variable {G J : OutputTest}

theorem unit_failure (n : ℕ) : UnitCost (failure n) :=
  fun _ _ x => miss_bounds (admission_bounds n x).1 (admission_bounds n x).2

theorem mass_of_failure (f : Coefficients) (r : Query) (h : Fin 7) :
    exhaustion f r h = outputMean f r h.val (failure h.val) := by
  unfold exhaustion outputMean score
  refine congrArg (@mean Coins _) ?_
  funext ω
  cases reached f r ω h.val <;> simp [paid,failure,miss]

theorem fresh_max (h : UnitCost G) (r : Query) (n : ℕ)
    (u : Tape) (p : Points) (x : Vector) :
    freshStep r n G u p x ≤ admission n x := by
  refine mean_mono fun a => ?_
  cases trial x a with
  | none => simp [paid]
  | some m => simpa only [paid,Option.some_ne_none,↓reduceIte] using
      (h u p (next u (level n) (point r p n) x m)).2

theorem UnitCost.positive (h : UnitCost G) : PositiveTest G :=
  fun u p x => (h u p x).1

theorem UnitCost.step (h : UnitCost G) (r : Query) (n : ℕ) :
    UnitCost (full r n G) := by
  intro u p x
  obtain ⟨hn,hu⟩ := admission_bounds n x
  have hw := (density_bounds hn hu).1
  exact ⟨mul_nonneg hw (h.positive.fresh r n u p x),
    (mul_le_mul_of_nonneg_left (fresh_max h r n u p x) hw).trans
      (retryWeight_floor 4096 hu le_rfl)⟩

def backward (r : Query) (n : ℕ) : ℕ → OutputTest → OutputTest
  | 0, G => G
  | k+1, G => full r n (backward r (n+1) k G)

theorem backward_eq (f : Coefficients) (r : Query) (n k : ℕ)
    (h : n+k ≤ 6) (G : OutputTest) :
    outputMean f r (n+k) G = outputMean f r n (backward r n k G) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k+1) = n+1+k by omega, ih _ (by omega)]
    exact outputMean_step f r ⟨n,by omega⟩ (by simp; omega) _

variable (P : Policy)

def retained (r : Query) (n : ℕ) (G : OutputTest) : OutputTest :=
  fun u p x => keep (P.cap n u p x) (admission n x) * freshStep r n G u p x

def leak (n : ℕ) : OutputTest :=
  fun u p x => lost (P.cap n u p x) (admission n x)

def law (f : Coefficients) (r : Query) : ℕ → OutputTest → ℝ
  | 0,G => outputMean f r 0 G
  | n+1,G => law f r n (retained P r n G)

theorem deviation (h : UnitCost G) (r : Query) (n : ℕ)
    (u : Tape) (p : Points) (x : Vector) :
    full r n G u p x ≤ retained P r n G u p x + leak P n u p x := by
  have hp := (admission_bounds n x).1
  have hd := mul_le_mul_of_nonneg_left (fresh_max h r n u p x)
    (sub_nonneg.mpr (min_le_right (P.cap n u p x) (density (admission n x))))
  unfold full retained leak
  rw [lost_eq _ hp,← sub_le_iff_le_add',← sub_mul]
  exact hd

variable (f : Coefficients) (r : Query)

theorem law_mono (n : ℕ) (h : ∀ u p x, G u p x ≤ J u p x) :
    law P f r n G ≤ law P f r n J := by
  induction n generalizing G J with
  | zero =>
    rw [law,law]
    refine mean_mono fun ω => ?_
    cases reached f r ω 0 with
    | none => exact le_rfl
    | some x => exact h _ _ _
  | succ n ih =>
    rw [law,law]
    apply ih
    intro u p x
    have hu := (admission_bounds n x).2
    apply mul_le_mul_of_nonneg_left _ (keep_nn (P.nonneg n u p x) hu)
    refine mean_mono fun a => ?_
    cases trial x a with
    | none => exact le_rfl
    | some m => exact h _ _ _

theorem fresh_add (n : ℕ) (G J : OutputTest) (u : Tape) (p : Points) (x : Vector) :
    freshStep r n (fun u p x => G u p x + J u p x) u p x =
      freshStep r n G u p x + freshStep r n J u p x := by
  unfold freshStep
  rw [← mean_add]
  refine congrArg (@mean (Attempt n) _) ?_
  funext a
  cases trial x a <;> simp [paid]

theorem add_law (n : ℕ) (G J : OutputTest) :
    law P f r n (fun u p x => G u p x + J u p x) =
      law P f r n G + law P f r n J := by
  induction n generalizing G J with
  | zero =>
    rw [law,law,law]
    exact mean_add (fun ω : Coins => G ω.1 ω.2.1 (native f)) (fun ω => J ω.1 ω.2.1 (native f))
  | succ n ih =>
    rw [law,law,law,← ih]
    refine congrArg (law P f r n) ?_
    funext u p x
    unfold retained
    rw [fresh_add, mul_add]

theorem full_step (n : ℕ) (hn : n < 6) (G : OutputTest) :
    outputMean f r (n+1) G = outputMean f r n (full r n G) :=
  outputMean_step f r ⟨n,by omega⟩ hn G

theorem upper (n : ℕ) (hn : n ≤ 6) (h : UnitCost G) :
    outputMean f r n G ≤ law P f r n G + ∑ i ∈ range n, law P f r i (leak P i) := by
  induction n generalizing G with
  | zero => simp [law]
  | succ n ih =>
    rw [full_step f r n hn,law,sum_range_succ]
    have hd := law_mono P f r n (deviation P h r n)
    rw [add_law] at hd
    refine le_trans (ih (by omega) (h.step r n)) ?_
    exact (add_le_add_left hd _).trans_eq (by ring)

theorem lower (n : ℕ) (hn : n ≤ 6) (h : UnitCost G) :
    law P f r n G ≤ outputMean f r n G := by
  induction n generalizing G with
  | zero => rw [law]
  | succ n ih =>
    rw [law,full_step f r n hn]
    refine le_trans ?_ (ih (by omega) (h.step r n))
    apply law_mono
    intro u p x
    exact mul_le_mul_of_nonneg_right (min_le_right _ _)
      (h.positive.fresh r n u p x)

theorem known (b : ℕ → ℝ) (h : ∀ i : Fin 7, law P f r i.val (failure i.val) +
    ∑ j ∈ range i.val, law P f r j (leak P j) ≤ b i.val) (i : Fin 7) :
    exhaustion f r i ≤ b i.val := by
  rw [mass_of_failure]
  exact (upper P f r i.val (by omega) (unit_failure _)).trans (h i)

theorem challenge (b : ℕ → ℝ)
    (budget : ∑ h : Fin 7, b h.val ≤ 1 / 2 ^ 128)
    (bounds : ∀ f r, ∃ Q : Policy, ∀ i : Fin 7, law Q f r i.val (failure i.val) +
      ∑ j ∈ range i.val, law Q f r j (leak Q j) ≤ b i.val) : Challenge := by
  refine ⟨fun h => b h.val, ?_, budget⟩
  intro g s h
  obtain ⟨Q,hQ⟩ := bounds g s
  exact known Q g s b hQ h

end AkitaOriginal.Stock.Retained
