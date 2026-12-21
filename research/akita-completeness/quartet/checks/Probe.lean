import Statement

open PairedLanes

private def decode (i : ℕ) : IO Position := do
  if i ≥ 128 then throw (IO.userError "expected a physical index below 128")
  return (Fin.ofNat 16 (i % 16), Fin.ofNat 8 (i / 16))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").mapM String.toNat? with
    | some [i, j, k, l] =>
      let a ← decode i
      let b ← decode j
      let c ← decode k
      let d ← decode l
      let flags := [opposite a b, exceptional a b c d, marked a b c d,
        few a b c d, PairedLanes.split a b c d]
      let values := [weight a, parity a, weight a * weight b * weight c * weight d]
      IO.println (String.intercalate " " ((values ++ flags.map Bool.toNat).map toString))
    | some [e, m, f, s, bound] =>
      let price := allowance e m f s
      let fits := decide (price ≤ (bound : ℚ) / 10^9)
      IO.println s!"{price.num} {price.den} {fits.toNat}"
    | _ => throw (IO.userError "expected four positions or counts and a bound")
