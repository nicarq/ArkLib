import ShellReps
import ExactShell

open AkitaFilter
namespace AkitaOriginal.Stock.Incidence.Cert

def G : ℕ := 10^8
def S : ℕ := 2^48
def T : ℕ := 10^5
def raw (j : ℕ) := (trigData >>> (50*(j%64))) % 2^50
def direction (i j : ℕ) := (codeAt i >>> (6*j)) % 64
def radius (i : ℕ) := codeAt i / 2^24
def plane (i t : ℕ) :=
  raw (direction i 0+t) + raw (direction i 1+t) + raw (direction i 2+t) + raw (direction i 3+t)

def numRad (i : ℕ) :=
  let u := 1299990000 - (radius i + 2)
  let v := 1230000000
  6 * 27^3 * G^6 * (v^6 + u^6)
def denRad (i : ℕ) := (1299990000 - (radius i + 2))^6 * 1230000000^6
def fr (i : ℕ) := numRad i * T / denRad i + 1
def gr (i : ℕ) := fr i * G / (radius i - 1) + 1

def direct (i j k : ℕ) :=
  max (Nat.dist (plane i 0) (plane j k)) (Nat.dist (plane i 48) (plane j (k+48)))
def gap (i k : ℕ) :=
  if k < 4 then
    min (direct i (i+k) 0) (min (direct i (i+k) 1) (direct i (i+k) 63)) * G / S - 1
  else radius (i+k) - radius i - 3

def steps : List (ℕ × ℕ) := [(1,2),(2,3),(3,4),(4,16),(16,64),(64,256),(256,1024),
  (1024,4096),(4096,8990)]

def segment (i k b : ℕ) :=
  if i+k < 8990 then (b-k) * (G / gap i k + 1) else 0

def bill (i : ℕ) := fr i * (steps.map fun p => segment i p.1 p.2).sum

def good (i : ℕ) : Bool :=
  let r := radius i
  let x := plane i 0 - 4*S
  let y := Nat.dist (plane i 48) (4*S)
  decide (1900000 < r ∧ r ≤ 4*G ∧ 4*S+4 < plane i 0 ∧
    1000*(y+4) ≤ 50*(x-4) ∧
    (S*(r-1)+6*G)^2 ≤ (x^2+y^2)*G^2 ∧
    (x^2+y^2)*G^2 ≤ (S*(r+2)-6*G)^2 ∧
    (i+1 < 8990 → r ≤ radius (i+1)) ∧
    direction i 0 % 32 ≠ direction i 1 % 32 ∧
    direction i 0 % 32 ≠ direction i 2 % 32 ∧
    direction i 0 % 32 ≠ direction i 3 % 32 ∧
    direction i 1 % 32 ≠ direction i 2 % 32 ∧
    direction i 1 % 32 ≠ direction i 3 % 32 ∧
    direction i 2 % 32 ≠ direction i 3 % 32) &&
    steps.all fun p => decide (i+p.1 < 8990 → 700 ≤ gap i p.1)

open Finset

def Checked (i n f g b : ℕ) : Prop :=
  (∀ j < n, good (i+j) = true) ∧
  (∑ j ∈ range n, fr (i+j)) = f ∧
  (∑ j ∈ range n, gr (i+j)) = g ∧
  (∑ j ∈ range n, bill (i+j)) = b

def checkRow (i n f g b : ℕ) :=
  allTo n (fun j => good (i+j)) &&
  decide (sumTo n (fun j => fr (i+j)) = f ∧ sumTo n (fun j => gr (i+j)) = g ∧
    sumTo n (fun j => bill (i+j)) = b)

theorem checked_of (i n f g b : ℕ) (h : checkRow i n f g b = true) : Checked i n f g b := by
  simpa only [checkRow, Bool.and_eq_true, allTo_iff, decide_eq_true_eq, sumTo_eq, Checked] using h

theorem Checked.append {i n f g b m f' g' b' : ℕ} (h : Checked i n f g b)
    (h' : Checked (i+n) m f' g' b') : Checked i (n+m) (f+f') (g+g') (b+b') := by
  obtain ⟨a,c,d,e⟩ := h
  obtain ⟨a',c',d',e'⟩ := h'
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · by_cases h : j < n
    · exact a j h
    · simpa only [add_assoc, Nat.add_sub_of_le (show n ≤ j by omega)] using a' (j-n) (by omega)
  all_goals rw [sum_range_add]; simp only [← add_assoc, c,d,e,c',d',e']

end AkitaOriginal.Stock.Incidence.Cert
