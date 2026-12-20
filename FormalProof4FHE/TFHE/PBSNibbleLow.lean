module
public import FormalProof4FHE.TFHE.PBSParallelChains
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)

/-- A 16-bit switched mask word is rounded at offsets 16 modulo 32.
The four least significant bits never straddle a boundary. -/
abbrev Digit := Fin 16
abbrev Block := RoundIdx → Digit
abbrev Stage := Fin 4
abbrev Draw := Stage → Block

def low (x : Z) : Digit := ⟨x.val % 16,by omega⟩
def liftDigit (x : Digit) : Z := x.val
def increment (x u : Digit) := liftDigit (x+u) - liftDigit x

theorem replace (x : Z) (u : Digit) :
    (x + increment (low x) u).val = 16*(x.val/16) + (low x + u).val := by
  rw [increment,liftDigit,liftDigit,Fin.val_add,Fin.val_sub,Fin.val_natCast,Fin.val_natCast]
  have hx : (low x).val = x.val % 16 := rfl
  omega

theorem extract (x : Z) (u : Digit) : low (x + increment (low x) u) = low x + u := by
  apply Fin.ext
  change (x + increment (low x) u).val % 16 = _
  rw [replace]
  omega

theorem rounded (x : Z) (u : Digit) :
    ((x + increment (low x) u).val + 16)/32 = (x.val+16)/32 := by
  rw [replace]
  omega

def bits (v : Vector) : Block := fun j => low (v j)
def offset (v u : Block) : Vector := fun j => increment (v j) (u j)

theorem moves (v : Vector) (u : Block) :
    bits (v + offset (bits v) u) = bits v + u := funext fun j => extract (v j) (u j)

theorem stays (v : Vector) (u : Block) :
    Transport.angles (v + offset (bits v) u) = Transport.angles v :=
  funext fun j => Fin.ext (rounded (v j) (u j))
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
