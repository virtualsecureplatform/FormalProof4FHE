module
public import FormalProof4FHE.TFHE.PBSBundleMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)

def span (i : Suffix) (x : Cipher) : ℕ :=
  if Direct.digit i bottom x = -2 then 284280 else 808568

theorem breadth_le (s : Finset Site) (x : Cipher) (i : Suffix) :
    span i x ≤ breadth (record s x) i := by
  by_cases hs : (i,bottom) ∈ s <;> by_cases hd : Direct.digit i bottom x = -2 <;>
    norm_num [span,breadth,record,cost,letter,binary,hs,hd]

def shifted (w : ℤ) := (w + 262144 * Tail.offset 2 7 + 131072) % 4294967296

theorem first_digit (i : Suffix) (x : Cipher) :
    Direct.digit i bottom x = ((Four.bucket (Five.word i x)).val % 4 : ℕ) - (2:ℤ) := by
  erw [Direct.digit,Four.field_eq]
  simp only [Four.fieldsOf,Five.word,pow_zero,Nat.div_one]

/-- The width includes the entire analysis shift, even at either endpoint. -/
theorem within (i : Suffix) (x : Cipher) (d : Fin 22136) :
    0 ≤ shifted (Five.word i x) - 262144 * start i x + 22135 - d.val ∧
    shifted (Five.word i x) - 262144 * start i x + 22135 - d.val < span i x := by
  by_cases h : Direct.digit i bottom x = -2 <;>
    simp only [start,span,binary,h,↓reduceIte,Four.bucket,shifted] <;>
    simp only [first_digit,Four.bucket] at h <;> omega

def witness (cs : List Cipher) (c : Choice (Priority.reduce cs).chosen) (x : Cipher) :=
  (Priority.reduce cs).stuck x ∧ record (Priority.reduce cs).chosen x = c

open scoped Classical in
def rep (cs : List Cipher) (c : Choice (Priority.reduce cs).chosen) : Cipher :=
  if h : ∃ x, witness cs c x then Classical.choose h else 0

theorem anchor (cs : List Cipher) (x : Cipher) (hx : (Priority.reduce cs).stuck x) (i : Suffix) :
    start i (rep cs (record (Priority.reduce cs).chosen x)) = start i x := by
  have h : ∃ y, witness cs (record (Priority.reduce cs).chosen x) y := ⟨x,hx,rfl⟩
  rw [rep,dite_eq_left h]
  exact same cs _ _ (Classical.choose_spec h).1 hx (Classical.choose_spec h).2 i
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
