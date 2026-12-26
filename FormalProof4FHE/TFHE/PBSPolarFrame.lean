module
public import FormalProof4FHE.TFHE.PBSPolarShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Key) (m : Inputs 1)

def view (v : Vector) := Merge.state t b 0 k (move m v)

theorem first :
    (Merge.state t b 0 k m).1 =
      ((-nearest (body t b k m - (residue (observed b k m)).tdiv 2) 5 : ℤ) : Fin 2048) := by
  change ((-nearest (body t b k m -
    (path (secret k.1) t k.2 (Merge.initial b k m)).addr.correction.tdiv 2) 5:ℤ) : Fin 2048) = _
  have he : (path (secret k.1) t k.2 (Merge.initial b k m)).addr.correction =
      residue (observed b k m) := by
    simp only [AddressData.correction,AddressData.res,Merge.as_vector]
    rfl
  rw [he]

theorem close {u v : Vector} (h : view t b k m u = view t b k m v) :
    rank (secret k.1) (observed b k (move m u)) ≤
      rank (secret k.1) (observed b k (move m v)) + 64 := by
  have he := congrArg Prod.fst h
  unfold view at he
  rw [first,first] at he
  exact window (secret k.1) he (congrArg Prod.snd h) (difference t b k m u v)

def pack (v : Vector) := code (secret k.1) (observed b k (move m v))

theorem inject {u v : Vector} (h : view t b k m u = view t b k m v)
    (he : pack b k m u = pack b k m v) : u = v := by
  have hl := recover (secret k.1) (u := observed b k (move m u))
    (v := observed b k (move m v)) (congrArg Prod.snd h) he
  rw [mask_move,mask_move] at hl
  exact add_left_cancel hl
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
