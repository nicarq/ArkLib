/-! ### The hazard check on the packed law of `X + U`

`X` is the sum of `rows` independent offset rows and `U` is uniform on `[-16, 15]`. The packed
number has one slot of `W2` bits per value, value `v` at slot `v + 496 rows + 16`, and scale
`σ = 2^(60 rows) * 32`. -/

def xNum (r rows : ℕ) : ℕ := r ^ rows * ksum (fun j => (2 ^ W2) ^ j) 32

def upT (X t : ℕ) : ℕ := X / (2 ^ W2) ^ t % (2 ^ W2 - 1)
def loT (X t : ℕ) : ℕ := X % (2 ^ W2) ^ (t + 1) % (2 ^ W2 - 1)

/-- Block `[t, t + wd)` of the upper-tail hazard: `T(t) e^{h (t + wd - 1 - τ)} ≤ c σ`, with
`e^h ≤ ep / 2^64`, `e^{-h} ≤ em / 2^64` and `c = cN / 2^100`. -/
def okUp (X τ σ em ep cN t wd : ℕ) : Bool :=
  if τ ≤ t + wd - 1 then
    upT X t * ep ^ (t + wd - 1 - τ) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (t + wd - 1 - τ))
  else upT X t * em ^ (τ - (t + wd - 1)) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (τ - (t + wd - 1)))

/-- Block `[t, t + wd)` of the lower-tail hazard. -/
def okLo (X τ σ em ep cN t wd : ℕ) : Bool :=
  if τ ≤ t then loT X (t + wd - 1) * em ^ (t - τ) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (t - τ))
  else loT X (t + wd - 1) * ep ^ (τ - t) * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * (τ - t))

def chkBlocks (ok : ℕ → ℕ → Bool) (start wd cnt : ℕ) : Bool :=
  (List.range cnt).all fun i => ok (start + i * wd) wd

/-- Blocks of width 16 below `τ - 240`, single slots on the next 512, blocks of width 16 above. -/
def chkAll (ok : ℕ → ℕ → Bool) (τ n : ℕ) : Bool :=
  chkBlocks ok 0 16 ((τ - 240) / 16) && chkBlocks ok (16 * ((τ - 240) / 16)) 1 512 &&
    chkBlocks ok (16 * ((τ - 240) / 16) + 512) 16 ((n - (16 * ((τ - 240) / 16) + 512)) / 16 + 1)

/-- `2^64 e^h` and `2^64 e^{-h}` rounded up, for `h = hn / 1000`. -/
def epN : ℕ → ℕ
  | 43 => 19257255175157411340 | 46 => 19315113685053849172 | _ => 19334438459515735070
def emN : ℕ → ℕ
  | 43 => 17670346257858925214 | 46 => 17617414656186555438 | _ => 17599806047302196160

def hazardOk (X rows hn cp cm : ℕ) : Bool :=
  chkAll (okUp X (496 * rows + 512) (2 ^ (60 * rows) * 32) (emN hn) (epN hn) cp) (496 * rows + 512)
      (1024 * rows + 32) &&
    chkAll (okLo X (496 * rows - 513) (2 ^ (60 * rows) * 32) (emN hn) (epN hn) cm) (496 * rows - 513)
      (1024 * rows + 32)

/-- The whole check for one coefficient `k`: the mass of the rounded row, six field rows at
`h = 0.043`, five field rows at `h = h1 / 1000` and at `h = 0.047`. -/
def chkRow (r h1 cp0 cm0 cp1 cm1 cp2 cm2 : ℕ) : Bool :=
  decide (r % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024) && hazardOk (xNum r 10) 10 43 cp0 cm0 &&
    hazardOk (xNum r 9) 9 h1 cp1 cm1 && hazardOk (xNum r 9) 9 47 cp2 cm2

