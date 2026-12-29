import ThirdFloorLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.ProductFloor

private def ordinary : Finset ℕ :=
  {137,335,484,674,850,989,2347,2352,2358,2368,2475,2480,2486,2496,2559}

private def constantSlots : Finset ℕ := {145,161,641,817,993,2385}

private def input : Coefficients := fun i =>
  let k := i.val / 2048
  let packet := fun s : ℕ => if k % 512 = s / 5 then 128 ^ (s % 5) else 0
  let digit := if i.val % 128 < 64 ∨ i.val % 4 = 0 then 4 else 0
  if k / 512 = 315 then
    ⟨(digit * (∑ s ∈ ordinary, packet s) + 32 * (∑ s ∈ constantSlots, packet s)) % modulus,
      Nat.mod_lt _ (by decide)⟩
  else ⟨0,by decide⟩

private def free : Finset ℕ :=
  {42,78,106,148,212,234,268,332,340,404,460,468,548,596,612}

private def fill (u v : Tape) : Tape :=
  fun i => if i.val / 2048 ∈ free then v i else u i

private def redraw (a : FreshDraw) (v : Tape) : FreshDraw := (fill a.1 v,a.2)

private def exchange : FreshDraw × Tape ≃ FreshDraw × Tape :=
  Function.Involutive.toPerm
    (fun p => (redraw p.1 p.2, fill p.2 p.1.1)) (by
      intro p
      have h (u v : Tape) : fill (fill u v) (fill v u) = u := by
        funext i
        unfold fill
        split <;> rfl
      simp [redraw,h])

private def cost (C : Vector → ℝ) (a : FreshDraw) : ℝ :=
  paid (fun b : BeforeOpening => C (b.output (a.2.1 1)))
    (beforeOpening input ThirdFloor.query a)

private def observed (C : Vector → ℝ) (a : FreshDraw) : ℝ :=
  mean fun v => cost C (redraw a v)

private theorem mean_redraw (C : Vector → ℝ) :
    mean (cost C) = mean (observed C) := by
  let : Nonempty Tape := ⟨fun _ => ⟨0,by decide⟩⟩
  have h := mean_reindex exchange (fun z => cost C z.1)
  rw [mean_prod_left, mean_prod_left (α := FreshDraw) (β := Tape)] at h
  simp only [mean_const] at h
  exact h

private theorem first_cost (C : Vector → ℝ) :
    firstThree input ThirdFloor.query (fun _ _ x => C x) = mean (observed C) := by
  rw [← mean_redraw, fresh_integral]
  simp only [FreshDraw, mean_prod_left]
  refine congrArg (@mean Tape _) (funext fun u => ?_)
  refine congrArg (@mean Points _) (funext fun p => ?_)
  unfold freshStep
  refine congrArg (@mean (Attempt 0) _) (funext fun a => ?_)
  unfold cost beforeOpening
  have hp₀ : point ThirdFloor.query p 0 = extend ThirdFloor.query := rfl
  have hp₁ : point ThirdFloor.query p 1 = extend (p 0) := rfl
  have hp₂ : point ThirdFloor.query p 2 = extend (p 1) := rfl
  simp only [hp₀, hp₁, hp₂]
  cases trial (native input) a with
  | none => simp [paid, mean_const]
  | some m₀ =>
    simp only [paid, Option.bind_eq_bind, Option.bind_some]
    refine congrArg (@mean (Attempt 1) _) (funext fun b => ?_)
    cases trial (next u (level 0) (extend ThirdFloor.query) (native input) m₀) b with
    | none => simp [mean_const]
    | some m₁ =>
      simp only [Option.bind_some]
      refine congrArg (@mean (Attempt 2) _) (funext fun c => ?_)
      cases trial (next u (level 1) (extend (p 0))
        (next u (level 0) (extend ThirdFloor.query) (native input) m₀) m₁) c <;> rfl

private theorem avg_nn {α : Type} [Fintype α] {F : α → ℝ}
    (h : ∀ x, 0 ≤ F x) : 0 ≤ mean F :=
  sum_nonneg fun x _ => mul_nonneg (by positivity) (h x)

private theorem nonnegative {C : Vector → ℝ} (h : ∀ x, 0 ≤ C x) (a : FreshDraw) :
    0 ≤ observed C a := by
  refine avg_nn (F := fun v => cost C (redraw a v)) fun v => ?_
  unfold cost
  cases beforeOpening input ThirdFloor.query (redraw a v) with
  | none => exact le_rfl
  | some b => exact h _

private theorem aggregate {e g m o s d x : ℝ} (hs : 0 < s)
    (start : 0.925 ≤ 2^52 * e) (keep : 0.995 * e ≤ g)
    (middle : 8400 * e ≤ m) (opening : 4815 * g ≤ o)
    (grid : 0.999 * (s*g + m - 28672*(e-g) + o - 13088*g) ≤ s*(d*x)) :
    0.919 ≤ 2^52 * (d*x) := by
  have he : 0 ≤ e := by linarith only [start]
  have h : 0.999 * g ≤ d*x := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith only [he,keep,middle,opening,grid]
  linarith only [start,keep,h]

private def mass (E : FreshDraw → Prop) : ℝ := mean fun a => flag (E a)

private def charge (E : FreshDraw → Prop) (M : FreshDraw → ℝ) : ℝ :=
  mean fun a => flag (E a) * M a

private theorem from_fibers (C : Vector → ℝ) (E G : FreshDraw → Prop)
    (M O : FreshDraw → ℝ) (s d : ℝ)
    (hc : ∀ x, 0 ≤ C x) (hs : 0 < s) (hd : 0 ≤ d)
    (start : 0.925 ≤ 2^52 * mass E) (keep : 0.995 * mass E ≤ mass (fun a => E a ∧ G a))
    (middle : 8400 * mass E ≤ charge E M) (cap : ∀ a, E a → M a ≤ 28672)
    (opening : 4815 * mass (fun a => E a ∧ G a) ≤ charge (fun a => E a ∧ G a) O)
    (grid : ∀ a, E a → G a → 0.999 * (s + M a + O a - 13088) ≤ s * (d * observed C a)) :
    0.919 ≤ 2^52 * (d * firstThree input ThirdFloor.query (fun _ _ x => C x)) := by
  rw [first_cost]
  apply aggregate hs start keep middle opening
  have h (a : FreshDraw) :
      0.999 * (s * flag (E a ∧ G a) + flag (E a) * M a -
        28672 * (flag (E a) - flag (E a ∧ G a)) + flag (E a ∧ G a) * O a -
        13088 * flag (E a ∧ G a)) ≤ s * (d * observed C a) := by
    have hp : 0 ≤ s * (d * observed C a) :=
      mul_nonneg hs.le (mul_nonneg hd (nonnegative hc a))
    by_cases he : E a
    · by_cases hg : G a
      · simpa only [flag, he, hg, and_self, ↓reduceIte, mul_one, one_mul, sub_self,
          mul_zero, sub_zero] using grid a he hg
      simp only [flag, he, hg, and_false, ↓reduceIte, one_mul, zero_mul, mul_zero]
      linarith only [hp, cap a he]
    simpa only [flag, he, false_and, ↓reduceIte, zero_mul, mul_zero, sub_zero, add_zero]
      using hp
  have ha := mean_mono h
  simp only [mean_scale,mean_add,mean_sub] at ha
  exact ha

private theorem separate {x : ℝ} (h : 0.919 ≤ 2^52 * (2^75 * x)) :
    1.8 / 2^128 < x := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2^128), mul_comm,
    show (2 : ℝ)^128 = 2 * (2^52 * 2^75) by norm_num, mul_assoc, mul_assoc]
  exact lt_of_lt_of_le (by norm_num : (1.8 : ℝ) < 2 * 0.919)
    (mul_le_mul_of_nonneg_left h (by norm_num))

private theorem mixed {x : ℝ} (h : 0.919 ≤ 2^52 * (2^81 * x)) :
    7.2 / 2^136 < x := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2^136), mul_comm,
    show (2 : ℝ)^136 = 8 * (2^52 * 2^81) by norm_num, mul_assoc, mul_assoc]
  exact lt_of_lt_of_le (by norm_num : (7.2 : ℝ) < 8 * 0.919)
    (mul_le_mul_of_nonneg_left h (by norm_num))

private def spike (j : TwoTail.Index) (x : Vector) : ℝ :=
  flag (72000 < TwoTail.column x j)

private theorem spike_nn (j : TwoTail.Index) : ∀ x, 0 ≤ spike j x :=
  fun _ => flag_nonneg _

private theorem spike_grid {m o c : ℝ} (hm : m ≤ 28672) (ho : o ≤ 14336)
    (hc : 0 ≤ c) (h : 41696 < 28672 + m + o → 0.999 ≤ 2^38 * c) :
    0.999 * (64 + m + o - 13088) ≤ 64 * ((29984 / 64 * 2^38) * c) := by
  by_cases hu : 41696 < 28672 + m + o
  · linarith only [hm,ho,h hu]
  linarith only [hc,hu]

private def spikeFloor : ℝ := 1 / 2^99

private theorem coefficient : 2^52 * ((29984 / 64 * 2^38) * spikeFloor) < (0.919 : ℝ) := by
  norm_num [spikeFloor]

attribute [local irreducible] spikeFloor mean

private theorem spike_total {x : ℝ}
    (h : 0.919 ≤ 2^52 * ((29984 / 64 * 2^38) * x)) :
    spikeFloor < x := by
  have hu := coefficient.trans_le h
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hu (by norm_num)) (by norm_num)

private theorem first_hit (j : TwoTail.Index) (E G : FreshDraw → Prop)
    (M O : FreshDraw → ℝ)
    (start : 0.925 ≤ 2^52 * mass E) (keep : 0.995 * mass E ≤ mass (fun a => E a ∧ G a))
    (middle : 8400 * mass E ≤ charge E M) (cap : ∀ a, E a → M a ≤ 28672)
    (opening : 4815 * mass (fun a => E a ∧ G a) ≤ charge (fun a => E a ∧ G a) O)
    (upper : ∀ a, E a → G a → O a ≤ 14336)
    (grid : ∀ a, E a → G a → 41696 < 28672 + M a + O a →
      0.999 ≤ 2^38 * observed (spike j) a) :
    spikeFloor < firstThree input ThirdFloor.query (fun _ _ x => spike j x) :=
  spike_total (from_fibers (spike j) E G M O 64 (29984 / 64 * 2^38)
    (spike_nn j) (by norm_num) (by norm_num) start keep middle cap opening
    (fun a he hg => spike_grid (cap a he) (upper a he hg)
      (nonnegative (spike_nn j) a) (grid a he hg)))

end AkitaOriginal.Stock.ProductFloor
