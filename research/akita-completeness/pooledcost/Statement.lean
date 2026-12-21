import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators

namespace PooledCost

-- residualrank/response.md:7-12
def scale : ℚ := 512 * 10 ^ 9
def alpha : ℚ := 3 / 5
def beta : ℚ := 37 / 25000
def gamma : ℚ := 200 / 199
def gap : ℚ := scale - alpha * 509958579976
def cutoff : ℚ := 1 - gap / (100 * scale)

-- historymass/README.md:9-13, pooledcost/law.md § What is averaged
structure Raw (n : ℕ) where
  mass : Fin n → ℚ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

-- residualrank/response.md:14-26
def mean {n : ℕ} (w : Raw n) (f : Fin n → ℚ) : ℚ := ∑ i, w.mass i * f i

-- lowcost/low_charge.md:7-17, signed/credit.md:3-9
structure Prefix (n : ℕ) where
  raw : Raw n
  W : Fin 512 → ℕ
  xD : ℚ
  pass : Fin n → Bool
  C : Fin n → Fin 512 → ℕ

-- lowcost/tariffs.py:9-18, columnlaw/sparse/price.py:20-32
structure Tariff where
  level : ℕ → ℕ
  cell : Fin 4 → ℕ → ℕ

-- lowcost/low_charge.md:7-17
def band (j : Fin 512) : Fin 4 :=
  if j.val < 80 then 0 else if j.val < 240 then 1 else if j.val < 272 then 2 else 3

-- lowcost/low_charge.md:7-17
def copies (j : Fin 512) : ℕ := if band j = 1 then 4 else 5

-- lowcost/low_charge.md:7-17, signed/credit.md:3, residualrank/response.md:30
structure Energy (n : ℕ) where
  raw : Raw n
  image : (j : Fin 512) → Fin (copies j) → ℕ
  other : Fin n → Fin 512 → ℕ
  centered : ℚ
  pass : Fin n → Bool

-- collective/README.md § Charging the 160 images together, residualrank/response.md:30
def priced {n : ℕ} (t : Tariff) (e : Energy n) : Prefix n where
  raw := e.raw
  W j := min (∑ k, t.cell (band j) (e.image j k))
    (copies j * t.cell (band j) ((∑ k, e.image j k) / copies j))
  xD := alpha / gap * e.centered
  pass := e.pass
  C i j := t.level (min 2850 (((∑ k, e.image j k) + e.other i j + 49) / 50))

variable {n : ℕ}

-- residualrank/response.md:7-16
def V (h : Prefix n) : ℚ := ∑ j, (h.W j : ℚ)
def allowance (h : Prefix n) : ℚ := alpha * V h
def credit (h : Prefix n) : ℚ := beta * V h
def bill (h : Prefix n) (i : Fin n) : ℚ := ∑ j, (h.C i j : ℚ)

-- residualrank/response.md:14-18
def proposal (h : Prefix n) (i : Fin n) : ℚ :=
  if h.pass i = true ∧ allowance h ≤ cutoff * scale then
    min (scale - allowance h) (max (bill h i - allowance h) 0)
  else 0

-- residualrank/response.md:23-26,42
def multiplier (x : ℚ) : ℚ :=
  if 99 / 100 ≤ x then 0 else if x ≤ 4 / 5 then 1 / (1 - x) else 5

-- residualrank/response.md:23-26,42
def response (h : Prefix n) : ℚ :=
  gamma / gap * multiplier h.xD * max (mean h.raw (proposal h) - credit h) 0

-- pooledcost/law.md § What is averaged
def pooled (h : Prefix n) (i : Fin n) : ℚ :=
  if h.pass i = true ∧ allowance h ≤ cutoff * scale then min scale (bill h i) else 0

-- pooledcost/law.md § A comparison with a variance
def variance (w : Raw n) (z : Fin n → ℚ) : ℚ :=
  mean w fun i => (z i - mean w z) ^ 2

-- pooledcost/law.md § A comparison with a variance
def Valid (h : Prefix n) (z : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ mean h.raw z < allowance h

-- pooledcost/law.md § A comparison with a variance
def charge (k : ℕ) (h : Prefix n) (z : Fin n → ℚ) : ℚ :=
  gamma / gap * multiplier h.xD *
    (mean h.raw (fun i => max (pooled h i - z i) 0) +
      (k : ℚ) / 10 ^ 9 * variance h.raw z / (allowance h - mean h.raw z))

-- historymass/README.md:9-13, residualrank/response.md:44-54
structure Reached (m n : ℕ) where
  mass : Fin m → ℚ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j ≤ 1
  history : Fin m → Prefix n

-- residualrank/response.md:44-54
def expected {m : ℕ} (d : Reached m n) : ℚ :=
  ∑ j, d.mass j * response (d.history j)

-- pooledcost/law.md § A comparison with a variance
def Goal (k : ℕ) : Prop :=
  ∀ {m n : ℕ} (d : Reached m n) (z : Fin m → Fin n → ℚ),
    (∀ j, Valid (d.history j) (z j)) →
    expected d ≤ ∑ j, d.mass j * charge k (d.history j) (z j)

-- pooledcost/law.md § A separate absolute bound, zerorow/README.md:23
def Ceiling (ppb : ℕ) : Prop :=
  ∀ {m n : ℕ} (d : Reached m n), (∀ j, 7726610880 ≤ V (d.history j)) →
    10 ^ 9 * expected d ≤ (ppb : ℚ)

end PooledCost
