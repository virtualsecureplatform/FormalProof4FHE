import FormalProof4FHE.LWE.GSWOneCircularGrid
import FormalProof4FHE.LWE.GSWOneCircularInterval
import FormalProof4FHE.LWE.GSWOneCircularUnrank

/-! Executable checks for the one-circular reductions. -/

namespace FormalProof4FHETest.GSWOneCircularSmoke

open FormalProof4FHE.LWE.GSWOneCircular

-- With all off-diagonal products zero the zero key and each unit vector
-- are possible, attaining the n+1 bound.
def sparse := Grid.candidates (q := 16) (W := 4) (n := 5) (by decide) (fun _ _ ↦ 0)

/-- info: true -/
#guard_msgs in
#eval sparse.length == 6
/-- info: true -/
#guard_msgs in
#eval sparse.contains [false, false, false, false, false]
/-- info: true -/
#guard_msgs in
#eval sparse.contains [true, false, false, false, false]
/-- info: true -/
#guard_msgs in
#eval !(sparse.contains [true, false, true, false, false])

-- Every off-diagonal form uses all coordinates. On the planted odd-parity
-- key, subtracting three from the constant compensates for that sum.
def planted (i : Fin 5) : Bool := i.val % 2 == 0

def dense := Grid.candidates (q := 16) (W := 4) (n := 5) (by decide)
  (fun i j ↦ (fun _ ↦ 1, if planted i && planted j then -4 else -3))

/-- info: true -/
#guard_msgs in
#eval dense.contains [true, false, true, false, true]
/-- info: true -/
#guard_msgs in
#eval decide (dense.length ≤ 6)

open FormalProof4FHE.LWE GSWOneCircular GSWOneCircular.Carry

def proj : Interval.Projection 3 1 := ⟨fun _ ↦ 1, fun _ ↦ 0⟩

def toy (s : Fin 3 → Bool) (e : ZMod 256) : BatchTranscript (ZMod 256) 3 1 :=
  let A : Matrix (Fin 3) (Fin 1) (ZMod 256) := fun _ _ ↦ 128
  (A, fun j ↦ Matrix.vecMul (GSWSelfKey.binaryEmbed s) A j + e)

def trial (s : Fin 3 → Bool) (e : ZMod 256) : Bool :=
  let X := toy s e
  let d := Interval.rule X proj 0 1 1 4
  let out := compile X 64 d
  let x : Fin 3 → ZMod 256 := GSWSelfKey.binaryEmbed s
  let delta := Product.value x out + 64 * x 0 * x 1
  decide (Interval.Pass X proj 0 1 1) &&
    decide (4 ∣ polynomial s X d + bit s 0 * bit s 1) &&
    decide ((LatticeCrypto.centeredRepr delta).natAbs ≤ 3) &&
    decide ((out.1 2).val % 64 ≠ 0)

/-- info: true -/
#guard_msgs in
#eval [false, true].all fun a ↦ [false, true].all fun b ↦ [false, true].all fun c ↦
  [0, 1, -1].all fun e ↦ trial ![a,b,c] e

namespace Layer
open FormalProof4FHE.LWE.GSWOneCircular.Interaction.Unrank
open FormalProof4FHE.LWE.GSWOneCircular.Extrapolate.Binomial

-- Enumerate every subset only in this small independent cross-check.
def exhaustive (n : ℕ) :=
  (List.range (n+1)).all fun j ↦
    let obtained := (Finset.range (binom n j)).image (select n j)
    decide (obtained = (Finset.univ : Finset (Fin n)).powersetCard j)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all exhaustive

-- The central layer here has over 2^500 members.
def large : Bool :=
  let c := binom 512 256
  let first := select 512 256 0
  let mid := select 512 256 (c/2)
  let last := select 512 256 (c-1)
  decide (2^500 < c ∧ first.card = 256 ∧ mid.card = 256 ∧ last.card = 256 ∧
    0 ∈ first ∧ 511 ∉ first ∧ 0 ∉ last ∧ 511 ∈ last ∧ first ≠ mid ∧ mid ≠ last)

/-- info: true -/
#guard_msgs in
#eval large

end Layer

end FormalProof4FHETest.GSWOneCircularSmoke
