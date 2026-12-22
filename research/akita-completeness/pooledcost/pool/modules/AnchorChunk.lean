import Pool.HalvedComponent

namespace PooledCost.AnchorChunk

open LinearMap Module Submodule

variable {F V W B : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]

theorem divide (P : V →ₗ[F] W) (rem : P.ker →ₗ[F] B)
    (split : rem.ker →ₗ[F] V) (unique : Function.Injective (P.comp split)) :
    finrank F V ≤ 2 * finrank F P.range + finrank F B := by
  have bounds := finrank_mono (range_comp_le_range split P)
  rw [finrank_range_of_inj unique] at bounds
  have a := finrank_range_add_finrank_ker P
  have b := finrank_range_add_finrank_ker rem
  have c := finrank_le rem.range
  omega

theorem paired (P : V →ₗ[F] W) (rem : P.ker →ₗ[F] B)
    (split : rem.ker →ₗ[F] V) (unique : Function.Injective (P.comp split))
    (inputs : 8192 + 256 ≤ finrank F V + 4095 + 1022)
    (spare : finrank F B ≤ 64) :
    4096 - finrank F P.range ≤ 2462 := by
  have a := divide P rem split unique
  omega

theorem residues :
    ((4294967197 : ℕ)^256 + (3^256)^19 * 3^60 * 4294967197^12) * (2^170)^2 <
       4294967197^256 * 4294967197^12 ∧
    ((4294967197 : ℕ)^256 + (3^219)^7 * (511^256)^2 * 4294967197^12) * (2^170)^2 <
       4294967197^256 * 4294967197^12 := by decide

end PooledCost.AnchorChunk
