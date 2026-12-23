module
public import FormalProof4FHE.TFHE.PBSShuffleSumCompress
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
/-
A board stores a 32-by-32 table of natural numbers in 40-bit fields.
The packed operations only propose counts. The proofs check each field
against the exact four-term recurrence in ℕ, including every wrap.
-/
abbrev C := Fin 32

def block := 40 * 32
def size := block * 32
def units : ℕ := ((1 <<< size)-1) / ((1 <<< block)-1)

def horiz (m : ℕ) (a : C) :=
  let d := 40 * a.val
  let mask := units * ((1 <<< d)-1)
  ((m <<< d) &&& (((1 <<< size)-1) - mask)) ||| ((m >>> (block-d)) &&& mask)

def vert (m : ℕ) (a : C) :=
  let d := block * a.val
  ((m <<< d) % (1 <<< size)) + (m >>> (size-d))

def advance (m : ℕ) (a : C) :=
  m + horiz m a + horiz m (-a) + vert m a

def run (a : C) (init : ℕ) : ℕ → ℕ
  | 0 => init
  | r+1 => advance (run a init r) a

def get (m : ℕ) (x y : C) := (m >>> (40*(32*y.val+x.val))) % (1 <<< 40)
def agrees (m p : ℕ) (a : C) : Prop :=
  ∀ x y : C, get p x y = get m x (y-a) + get m (x-a) y + get m x y + get m (x+a) y

def base (r : ℕ) := run 1 1 r

def checker (N r t : ℕ) (a : C) : Prop :=
  (∀ j : Fin t, agrees (run a (base r) j) (run a (base r) (j.val+1)) a) ∧
   ∀ x y : C, get (run a (base r) t) x y ≤ N
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
