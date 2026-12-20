module
public import FormalProof4FHE.TFHE.PBSPairFibres
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
open Signed (Fingerprint marks)
open Pivot (Site)
open Sparse (Bits)
set_option exponentiation.threshold 18000

/-- Only six ordered pairs of digits have the same two parity bits. -/
def letter (x y : ℤ) : Fin 6 :=
  if x = -2 then 0 else if x = 0 then 1 else
  if x = -1 then (if y = -1 then 2 else 3) else if y = -1 then 4 else 5

def unpack (z : Fin 6) : ℤ × ℤ :=
  if z = 0 then (-2,-2) else if z = 1 then (0,0) else
  if z = 2 then (-1,-1) else if z = 3 then (-1,1) else
  if z = 4 then (1,-1) else (1,1)

theorem decode (x y : ℤ) (hx : -2 ≤ x ∧ x < 2) (hy : -2 ≤ y ∧ y < 2)
    (h : ∀ b, Rectangle.bit x b = Rectangle.bit y b) : unpack (letter x y) = (x,y) := by
  have ha := h false
  have hb := h true
  obtain ⟨_,_⟩ := hx
  obtain ⟨_,_⟩ := hy
  interval_cases x <;> interval_cases y <;>
    first | rfl | exact absurd ha (by decide +kernel) | exact absurd hb (by decide +kernel)

def code (x y : Cipher) (i : Site) := letter (Direct.digit i.1 i.2 x) (Direct.digit i.1 i.2 y)

theorem recover (x y : Cipher) (h : bitRow x = bitRow y) (i : Site) :
    unpack (code x y i) = (Direct.digit i.1 i.2 x,Direct.digit i.1 i.2 y) :=
  decode _ _ (Five.digit_range i.1 i.2 x) (Five.digit_range i.1 i.2 y)
    fun b => (Sparse.read x i.1 i.2 b).symm.trans ((congrFun h _).trans (Sparse.read y _ _ _))
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
