import Pool.ImageShifts
import Pool.MissingRows

namespace PooledCost.ChunkOrbit

open Module LinearMap

variable {F V W B : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]

theorem window (v : ℕ → F) (θ : F) (i n : ℕ) :
    (∑ j ∈ Finset.range n, θ^j * v (i+j)) -
      θ * (∑ j ∈ Finset.range n, θ^j * v (i+1+j)) = v i - θ^n * v (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, add_sub_add_comm, ih,
      pow_succ, show i+1+n = i+(n+1) by omega]
    ring

theorem injective (v : ℕ → F) (θ : F) (nonroot : 1 + θ^2048 ≠ 0)
    (period : ∀ i, v (i+2048) = -v i)
    (vanish : ∀ i, ∑ j ∈ Finset.range 256, θ^j * v (i+j) = 0) :
    ∀ i, v i = 0 := by
  have step (i : ℕ) : v i = θ^256 * v (i+256) := by
    have eq := window v θ i 256
    rw [vanish, vanish, mul_zero, sub_zero] at eq
    exact sub_eq_zero.mp eq.symm
  intro i
  have repeatStep (n : ℕ) : v i = θ^(256*n) * v (i+256*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = _ := ih
        _ = _ := by
          rw [step (i+256*n), Nat.mul_succ, pow_add, ← mul_assoc, Nat.add_assoc]
  have eq := repeatStep 8
  rw [show 256*8 = 2048 by decide, period] at eq
  apply (mul_eq_zero.mp (show (1+θ^2048) * v i = 0 from ?_)).resolve_left nonroot
  rw [add_mul, one_mul]
  rw [mul_neg] at eq
  exact eq_neg_iff_add_eq_zero.mp eq

theorem rank (obs : V →ₗ[F] W) (orbit : V →ₗ[F] (Fin 256 → B))
    (faithful : Function.Injective orbit)
    (D : Submodule F B) (lands : ∀ v, obs v = 0 → ∀ j, orbit v j ∈ D) :
    finrank F V ≤ finrank F W + 256 * finrank F D := by
  let restricted : ker obs →ₗ[F] (Fin 256 → D) :=
    LinearMap.pi fun j =>
      (((LinearMap.proj j).comp orbit).comp (ker obs).subtype).codRestrict D
        (fun x => lands x x.property j)
  have mono : Function.Injective restricted := by
    intro x y he
    apply Subtype.ext
    apply faithful
    ext i
    exact congrArg Subtype.val (congrFun he i)
  have c := LinearMap.finrank_le_finrank_of_injective mono
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at c
  rw [← LinearMap.finrank_range_add_finrank_ker obs]
  exact Nat.add_le_add (Submodule.finrank_le _) c

theorem extract (n r : ℕ) (active : 2960 ≤ n) (deleted : r ≤ 151956) :
    1000 * 11878 + 2750*n + 65*r ≤ 10100*n := by
  omega

theorem budget (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1060207) (image : 10^9*y ≤ 2792692) :
    10^9*joint ≤ 3887597 := by
  linarith only [bound, response, image]

end PooledCost.ChunkOrbit
