import ExactShell
import PoolBijection

open Finset AkitaAnnulus
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock
attribute [local irreducible] AkitaFilter.shell

def core := AkitaFilter.innerSet 128

theorem evalOdd_eq (c : (Fin 128 → ℤ)) (k : Fin 128) :
    evalOdd c k = AkitaFilter.eval c (AkitaFilter.oddRoot 128 k.val) := by
  unfold evalOdd AkitaFilter.eval AkitaFilter.oddRoot
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem shell31_iff (c : (Fin 128 → ℤ)) : Shell31 c ↔ AkitaFilter.IsShell 31 c := by
  unfold Shell31 AkitaFilter.IsShell
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> convert h

theorem mem_core (c : (Fin 128 → ℤ)) : c ∈ core ↔ Shell31 c ∧ Inner c := by
  unfold core AkitaFilter.innerSet AkitaFilter.inner
  rw [AkitaFilter.mem_level, shell31_iff, AkitaFilter.spectral_iff]
  exact and_congr_right fun _ => forall_congr' fun k => by rw [evalOdd_eq]; rfl

theorem mem_outer (c : (Fin 128 → ℤ)) : c ∈ AkitaFilter.outerSet 128 ↔ Shell31 c ∧ Outer c := by
  unfold AkitaFilter.outerSet AkitaFilter.outer
  rw [AkitaFilter.mem_level, shell31_iff, AkitaFilter.spectral_iff]
  exact and_congr_right fun _ => forall_congr' fun k => by rw [evalOdd_eq]

theorem core_isotropic : Isotropic core where
  mean i := AkitaFilter.innerSet_mean i
  cross _ _ hij := AkitaFilter.innerSet_cross rfl hij
  diag i := AkitaFilter.innerSet_diag rfl i

theorem core_floor : AkitaFilter.accFloor ≤ #core :=
  AkitaFilter.accFloor_le (d := 128) rfl ⟨subset_refl _, AkitaFilter.innerSet_subset_outerSet⟩

theorem core_nonempty : core.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide +kernel : 0 < AkitaFilter.accFloor) core_floor)

def acceptedRows (F : AkitaAnnulus.Filter) := (AkitaFilter.shell 128 31).filter F.acc

theorem acceptedRows_iff (F : AkitaAnnulus.Filter) (c : (Fin 128 → ℤ)) :
    c ∈ acceptedRows F ↔ Shell31 c ∧ F.acc c := by
  rw [acceptedRows, mem_filter, AkitaFilter.mem_shell, shell31_iff]

theorem rows_sandwich (F : AkitaAnnulus.Filter) : AkitaFilter.Sandwich (acceptedRows F) := by
  constructor
  · intro c hc
    have ha := (mem_core c).mp hc
    exact (acceptedRows_iff F c).mpr ⟨ha.1, F.inner c ha.2⟩
  · intro c hc
    have ha := (acceptedRows_iff F c).mp hc
    exact (mem_outer c).mpr ⟨ha.1, F.outer c ha.2⟩

def acceptedWords (F : AkitaAnnulus.Filter) : Finset (Fin (2 ^ 130)) := univ.filter (fun c => accB F c = true)

theorem acceptedWords_iff (F : AkitaAnnulus.Filter) (c : (Fin (2 ^ 130))) :
    c ∈ acceptedWords F ↔ inRange31 c.val ∧ F.acc (mask31 c.val) := by
  simp [acceptedWords, accB]

theorem count_accepted (F : AkitaAnnulus.Filter) : #(acceptedWords F) = #(acceptedRows F) := by
  refine card_bij (fun c _ => mask31 c.val) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hr,ha⟩ := (acceptedWords_iff F c).mp hc
    exact (acceptedRows_iff F _).mpr ⟨maskBij.range _ hr, ha⟩
  · intro c hc d hd he
    exact maskBij.inj _ _ ((acceptedWords_iff F _).mp hc).1 ((acceptedWords_iff F _).mp hd).1 he
  · intro m hm
    obtain ⟨hs,ha⟩ := (acceptedRows_iff F m).mp hm
    obtain ⟨c,hr,rfl⟩ := maskBij.surj _ hs
    exact ⟨c,(acceptedWords_iff F c).mpr ⟨hr,ha⟩,rfl⟩

def PoolSize (n W : ℕ) : Prop :=
  ∀ A : Finset (Fin (2 ^ 130)), AkitaFilter.accFloor ≤ #A →
    #(AkitaFilter.poolFail A n W) * 2 ^ 79 ≤ Fintype.card (Fin (2 ^ 130)) ^ n

theorem size4 : PoolSize 172 8 := AkitaFilter.pool_runout_L4 (Fintype.card_fin _)
theorem size5 : PoolSize 165 7 := AkitaFilter.pool_runout_L5 (Fintype.card_fin _)
theorem size6 : PoolSize 151 5 := AkitaFilter.pool_runout_T (Fintype.card_fin _)

theorem pool_short {n W : ℕ} (hs : PoolSize n W) (F : AkitaAnnulus.Filter) :
    uPr (Fin n → (Fin (2 ^ 130))) (fun a => #(univ.filter fun i => accB F (a i) = true) < W)
      ≤ 1 / 2 ^ 79 := by
  have hf : AkitaFilter.accFloor ≤ #(acceptedWords F) := by
    rw [count_accepted]
    exact AkitaFilter.accFloor_le rfl (rows_sandwich F)
  have he : (univ.filter (fun a : Fin n → (Fin (2 ^ 130)) => #(univ.filter fun i =>
      accB F (a i) = true) < W)) = AkitaFilter.poolFail (acceptedWords F) n W := by
    ext a
    simp [AkitaFilter.poolFail, acceptedWords]
  rw [uPr_eq, cardP_eq, he, Fintype.card_fun, Fintype.card_fin n]
  have hpos : 0 < Fintype.card (Fin (2 ^ 130)) ^ n := pow_pos Fintype.card_pos _
  exact frac_aux (hs (acceptedWords F) hf) hpos

private theorem ratio_from_counts {x y z w : ℕ}
    (ha : x = z) (hb : y = w) (h : 99909 * z ≤ 100000 * w) :
    (1 - 91 / 100000 : ℝ) * x ≤ y := by
  rw [ha, hb]
  exact ratio_aux h

private theorem candidate_count (F : AkitaAnnulus.Filter) :
    (cardP fun c => accB F c = true) = #(acceptedRows F) := by
  rw [cardP_eq]
  exact count_accepted F

theorem core_ratio (F : AkitaAnnulus.Filter) (band : AkitaFilter.AnnulusOne 128) :
    (1 - 91 / 100000 : ℝ) * (cardP fun c => accB F c = true : ℝ) ≤ cardP InnC := by
  exact ratio_from_counts (candidate_count F)
    (card_innC maskBij (I := AkitaFilter.innerSet 128) mem_core)
    (AkitaFilter.inner_ratio (d := 128) rfl (rows_sandwich F)
      (AkitaFilter.annulusBound_of_one rfl band))

theorem core_law {n W : ℕ} (hs : PoolSize n W) (F : AkitaAnnulus.Filter)
    (band : AkitaFilter.AnnulusOne 128) :
    PoolLaw F core W n ((1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ W) :=
  poolLaw_of maskBij mem_core core_nonempty F n W one_div_two_pow_le
    (by norm_num : (91 : ℝ) / 100000 ≤ 1) (pool_short hs F) (core_ratio F band)

end AkitaOriginal.Stock
