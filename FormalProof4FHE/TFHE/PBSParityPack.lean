module
public import FormalProof4FHE.TFHE.PBSParityLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Pivot (Site Col Slot col parts total_size)
open Signed (marks Fingerprint)

abbrev Data (U : Finset Col) := ∀ j : Site, Fin (radix (parts U j))

def encode (U : Finset Col) (x : Cipher) : Data U := fun j =>
  ⟨code (parts U j) (Direct.digit j.1 j.2 x),valid _ _ (Five.digit_range _ _ _)⟩

theorem agree (U : Finset Col) (x y : Cipher) (h : encode U x = encode U y) :
    ∀ j ∈ U, doubled x (col j) = doubled y (col j) := by
  rintro ⟨⟨i,r⟩,k⟩ hk
  rw [value,value]
  exact parity (parts U (i,r)) _ _ (Five.digit_range _ _ _) (Five.digit_range _ _ _)
    (congrArg Fin.val (congrFun h (i,r))) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)

theorem restore (U : Finset Col) (x y : Cipher) (h : encode U x = encode U y)
    (he : ∀ j, doubled x (col j) = doubled y (col j)) : marks x = marks y := by
  have hh (i : Suffix) (r : Fin stock.ksRows) : Direct.digit i r x = Direct.digit i r y := by
    refine decode _ _ (Five.digit_range _ _ _) (Five.digit_range _ _ _) (fun k => ?_)
      (sign (parts U (i,r)) _ _ (Five.digit_range _ _ _) (Five.digit_range _ _ _)
        (congrArg Fin.val (congrFun h (i,r))))
    rw [←value,←value]
    exact he _
  have hs (i : Suffix) (r : Fin stock.ksRows) :
      ksDigit stock (x (some (rear i))).toNat r = ksDigit stock (y (some (rear i))).toNat r :=
    hh _ _
  funext d
  simp only [marks,coeff,hs]
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
