import ShellCheck
import ShellAverage

open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

def η := oddRoot 32 0
def z (i : ℕ) := ∑ j : Fin 4, η ^ direction i j.val

@[simp] theorem norm_eta : ‖η‖ = 1 := norm_eq_one_of_pow_eq_neg_one (oddRoot_pow _)

theorem eta_mod (k : ℕ) : η ^ (k % 64) = η ^ k := by
  have h : η ^ 64 = 1 := by
    rw [show 64 = 32*2 by decide, pow_mul, show η ^ 32 = -1 from oddRoot_pow _]
    norm_num
  calc
    _ = η ^ (k%64+64*(k/64)) := by rw [pow_add, pow_mul,h,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem eta_48 : η ^ 48 = -Complex.I := by
  have h : η ^ 16 = Complex.I := by
    rw [η, oddRoot, ← Complex.exp_nat_mul]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  rw [show 48 = 32+16 by decide, pow_add, show η ^ 32 = -1 from oddRoot_pow _, h, neg_one_mul]

theorem natDist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ) - b| := by
  unfold Nat.dist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]

theorem raw_error (j : ℕ) :
    |(raw j : ℝ) - S - S*(η^j).re| ≤ 1 := by
  have ht : ∀ i : Fin 64, (raw i.val : ℤ) - S = (cosTable[4*i.val]?).getD 0 := by
    decide +kernel
  have h : (raw j : ℝ) - S = (((cosTable[4*(j%64)]?).getD 0 : ℤ) : ℝ) := by
    have h' := ht ⟨j%64, by omega⟩
    have hh : raw (j%64) = raw j := by simp [raw]
    rw [← hh]
    exact_mod_cast h'
  have hp (k : ℕ) : η ^ k = Complex.exp (((Real.pi * (4*k) / 128 : ℝ) : ℂ) * Complex.I) := by
    rw [η,oddRoot,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h,← eta_mod j,hp,Complex.exp_ofReal_mul_I_re]
  have he := cosTable_error ⟨4*(j%64),by omega⟩
  simp only [S, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at he ⊢
  exact he

theorem raw_im (j : ℕ) :
    |(raw (j+48) : ℝ) - S - S*(η^j).im| ≤ 1 := by
  simpa [pow_add, eta_48, Complex.mul_re] using raw_error (j+48)

theorem plane_error (i t : ℕ) :
    |(plane i t : ℝ) - 4*S - S*(η^t * z i).re| ≤ 4 := by
  have h : η^t * z i = ∑ j : Fin 4, η^(direction i j.val+t) := by
    simp only [z,mul_comm (η^t),sum_mul,pow_add]
  rw [h,Fin.sum_univ_four]
  simp only [plane,Nat.cast_add,Complex.add_re,Fin.val_zero,Fin.val_one,
    show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl]
  have h0 := abs_le.mp (raw_error (direction i 0+t))
  have h1 := abs_le.mp (raw_error (direction i 1+t))
  have h2 := abs_le.mp (raw_error (direction i 2+t))
  have h3 := abs_le.mp (raw_error (direction i 3+t))
  rw [abs_le]
  constructor <;> linarith

theorem plane_im (i t : ℕ) :
    |(plane i (t+48) : ℝ) - 4*S - S*(η^t * z i).im| ≤ 4 := by
  have h : η^(t+48)*z i = (η^t*z i)*(-Complex.I) := by rw [pow_add,eta_48];ring
  simpa [h,Complex.mul_re] using plane_error i (t+48)

end
end AkitaOriginal.Stock.Incidence.Cert
