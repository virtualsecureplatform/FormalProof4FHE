module
public import FormalProof4FHE.TFHE.PBSPairSix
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

theorem marks_of_digits (x y : Cipher)
    (h : ∀ i : Site, Direct.digit i.1 i.2 x = Direct.digit i.1 i.2 y) :
    marks x = marks y := by
  apply Pivot.equal_marks
  rintro ⟨⟨i,r⟩,l⟩
  have he : Direct.digit i r x = Direct.digit i r y := h (i,r)
  rw [Pivot.col,Signed.signed_slot,Signed.signed_slot,he]

theorem injective (x y u v : Cipher) (hp : bitRow x = bitRow y)
    (hq : bitRow u = bitRow v) (hc : code x y = code u v) :
    marks x = marks u ∧ marks y = marks v := by
  have h (i : Site) := (recover x y hp i).symm.trans
    ((congrArg unpack (congrFun hc i)).trans (recover u v hq i))
  exact ⟨marks_of_digits _ _ fun i => congrArg Prod.fst (h i),
    marks_of_digits _ _ fun i => congrArg Prod.snd (h i)⟩

def menu (A : Finset Bits) := (Sparse.signed A).filter fun z => ∃ c, bitRow c ∈ A ∧ marks c = z

theorem listed (A : Finset Bits) (c : Cipher) (h : bitRow c ∈ A) : marks c ∈ menu A :=
  Finset.mem_filter.mpr ⟨Sparse.listed h,c,h,rfl⟩

theorem represent (A : Finset Bits) (z : ↥(menu A)) :
    ∃ c, bitRow c ∈ A ∧ marks c = z.val :=
  (Finset.mem_filter.mp z.property).2
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
