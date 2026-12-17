import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AkitaConsecutive

theorem energyGap (w h x p m c e : ℝ)
    (hw : h ≤ 1150000000) (hx : x ≤ 20984545 + 430000) (hm : m ≤ 1382978)
    (hc : c ≤ 49152) (he : e ≤ x + 12/(11*1024)*w + p + c)
    (hbad : 24900000 < e) :
    828000 < 12/(11*1024)*max 0 (w-h) + (p-m) := by
  linarith [le_max_right (0:ℝ) (w-h)]

theorem squareBudget (w p bad : ℝ)
    (hw : w ≤ (1001/480)*190000000000000)
    (hp : p ≤ 176196389)
    (hb : bad*828000^2 ≤ (12/(11*1024))^2*w + p) :
    bad ≤ 913/1000000 := by linarith

theorem conditionalGuarantee (a b c d bad : ℝ)
    (ha : a ≤ 913/1000000) (hb : b ≤ 46/1000000)
    (hc : c ≤ 3/1000000) (hd : d ≤ 1/1000000)
    (hs : bad ≤ a+b+c+d) : 1-bad ≥ 999037/1000000 := by linarith

#print axioms energyGap
#print axioms squareBudget
#print axioms conditionalGuarantee

end AkitaConsecutive
