import FormalProof4FHE.TFHE.PBSRootCheck

/-! A portable test table generated on the exact integer grid. Used to
exercise --table-proof independently of the optional C++ integration. -/

open FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham.Roots

private def fixed53 (x : Int) := ((x + 2^53) / 2^54) * 2^54

def main : IO Unit := do
  let mut p := one
  for _ in [:2048] do
    IO.println s!"{fixed53 p.re} {fixed53 p.im}"
    p := step p
