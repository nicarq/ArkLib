import Pool.TariffInputs
import Pool.Assembly
import Mathlib.Tactic.Positivity

namespace PairedLanes.Pricing

-- pairedlanes/totals_mean.py:8-11,65-98. Rates use millionths and spectra use thousandths.
def digitOffset (s r : Triple) : ℕ :=
  (s.1 + 1) * r.1 + (s.2.1 + 30 + 15 * 14000) * r.2.1 + (s.2.2 + 2000) * r.2.2

def coefficients (base : ℕ) (rate : Triple × Triple → Triple) : ℕ × ℕ :=
  (base * 10^12 + pointFee + 1000 * (digits.map (fun d => digitOffset d.1 (rate d.2))).sum,
   331500 * (digits.map (fun d => (rate d.2).2.2)).sum)

def quote (fees : ℕ × ℕ) (quartic : ℚ) : ℚ :=
  (fees.1 : ℚ) / 10^12 + (fees.2 : ℚ) / 10^6 * quartic

def response := coefficients responseBase Prod.snd

def direct := coefficients directBase Prod.fst

def quartic := allowance (count exceptional) (count marked) (count few) (count PairedLanes.split)

theorem response_fees : response = (580798978459636021, 11151249603000) := by
  decide +kernel

theorem direct_fees : direct = (3048916352939759021, 10972106340000) := by
  decide +kernel

theorem old_quotes :
    625403 < quote response (4 / 1000) ∧ quote response (4 / 1000) ≤ 625404 ∧
    3092804 < quote direct (4 / 1000) ∧ quote direct (4 / 1000) ≤ 3092805 := by
  rw [response_fees, direct_fees]
  norm_num [quote]

theorem quote_of_goal {ppb : ℕ} (h : Goal ppb) (fees : ℕ × ℕ) :
    quote fees quartic ≤ quote fees ((ppb : ℚ) / 10^9) := by
  have cap : quartic ≤ (ppb : ℚ) / 10^9 := h
  unfold quote
  gcongr

end PairedLanes.Pricing
