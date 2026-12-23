module

public import FormalProof4FHE.TFHE.PBSTail

@[expose] public section

/-! An executable, integer-only test for Boolean lookup windows. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

/-- Coefficient zero of X^(2048 - index) times the constant positive
test vector. The exponent 2048 acts as the identity. -/
def testVectorBit (index : Int) : Bool :=
  let exponent := 2048 - index % 2048
  decide (exponent = 0 ∨ 1024 < exponent)

namespace Words

abbrev Index := Fin 1024
abbrev LUT := Index → Bool

def position (j : Int) : Index := ⟨(j % 1024).toNat, by omega⟩

def positive : LUT := fun _ => true

def encodeWord (b : Bool) : Int := if b then 2^29 else -(2^29)

/-- Each of two entries fills half of the stored polynomial. -/
def halves (a b : Bool) : LUT := fun i => if i.val < 512 then a else b

/-- The least significant bit encodes coefficient zero. -/
def packed (data : Nat) : LUT := fun i => data.testBit i.val

/-- The second half of the rotation grid negates the stored polynomial. -/
def readBit (lut : LUT) (j : Int) : Bool :=
  if lut (position j) then testVectorBit j else !testVectorBit j

/-- Check all rotation indices within 1/8 of the center in high-word
units. At most 256 steps on either side of its floor need consideration.
Both boundary comparisons are strict. -/
def checkWindow (lut : LUT) (center : Int) (bit : Bool) : Bool :=
  (List.range 513).all fun k =>
    let j := center / 2^21 + k - 256
    let d := j*2^21 - center
    decide (-(2^29) < d ∧ d < 2^29 → readBit lut j = bit)

/-- The two-input level-1 HomGate instantiations in TFHEpp's gate.hpp. -/
inductive Gate where
  | nand | nor | xnor | andGate | orGate | xorGate | andNY | andYN | orNY | orYN
  deriving Repr

namespace Gate

structure Form where
  left : Int
  right : Int
  offset : Int

/-- The offset is in multiples of the level-1 message amplitude. -/
def form : Gate → Form
  | nand => ⟨-1,-1,1⟩
  | nor => ⟨-1,-1,-1⟩
  | xnor => ⟨-2,-2,-2⟩
  | andGate => ⟨1,1,-1⟩
  | orGate => ⟨1,1,1⟩
  | xorGate => ⟨2,2,2⟩
  | andNY => ⟨-1,1,-1⟩
  | andYN => ⟨1,-1,-1⟩
  | orNY => ⟨-1,1,1⟩
  | orYN => ⟨1,-1,1⟩

def truth (g : Gate) (a b : Bool) : Bool :=
  match g with
  | nand => !(a && b)
  | nor => !(a || b)
  | xnor => a == b
  | andGate => a && b
  | orGate => a || b
  | xorGate => a != b
  | andNY => !a && b
  | andYN => a && !b
  | orNY => !a || b
  | orYN => a || !b

def center (g : Gate) (a b : Bool) : Int :=
  g.form.left * encodeWord a + g.form.right * encodeWord b + g.form.offset * 2^29

/-- Amplification of a common deterministic error bound on the operands. -/
def weight (g : Gate) : Nat := g.form.left.natAbs + g.form.right.natAbs

def proxy (g : Gate) (p : Params) : Rat :=
  ((g.form.left : Rat)^2 + (g.form.right : Rat)^2) * p.bkSD^2

end Gate

end Words
end FormalProof4FHE.TFHE.PBSCheck.Tail
