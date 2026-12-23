module
public import FormalProof4FHE.TFHE.PBSPhaseSumCompress
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

abbrev Alphabet := Fin 4
abbrev WordPair := Z × Z
abbrev LayerWord := Site → Alphabet
abbrev Row := Site → WordPair

def value (a : Alphabet) := (a.val:ℤ) - 2

def encode (x : Cipher) (i : Site) : Alphabet :=
  ⟨(Direct.digit i.1 i.2 x + 2).toNat,by have h := Five.digit_range i.1 i.2 x;omega⟩

theorem actual (x : Cipher) (i : Site) : value (encode x i) = Direct.digit i.1 i.2 x := by
  have h := Five.digit_range i.1 i.2 x
  simp only [value,encode]
  omega

theorem recover (x y : Cipher) (h : encode x = encode y) : Signed.marks x = Signed.marks y :=
  Pair.marks_of_digits x y fun i => by rw [←actual,←actual,h]

def raw (a : Alphabet) : WordPair := (Five.valueAt (value a) 0,Five.valueAt (value a) 1)
def letter (k : Z) (a : Alphabet) : WordPair := (k * (raw a).1,k * (raw a).2)
def row (k : Z) := PhaseSum.parallel (ι := Site) (letter k) ∘ encode

def oct (a : Alphabet) := (Five.reduce (raw a).1,Five.reduce (raw a).2)

theorem zero : oct 0 = (0,1) := by decide +kernel
theorem one : oct 1 = (1,0) := by decide +kernel
theorem two : oct 2 = (0,0) := by decide +kernel
theorem three : oct 3 = (-1,0) := by decide +kernel
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
