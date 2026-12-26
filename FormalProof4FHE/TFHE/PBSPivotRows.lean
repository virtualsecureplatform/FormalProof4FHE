module
public import FormalProof4FHE.TFHE.PBSPivotSelect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Signed (marks signed_slot)
abbrev Site := Suffix × Fin stock.ksRows
abbrev Col := Site × Fin (halfStep stock.ksBits)
def col (j : Col) : Direction := singleRow j.1.1 j.1.2 j.2 1

theorem equal_digit (x y : Cipher) (h : ∀ j, marks x (col j) = marks y (col j)) (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r x = Direct.digit i r y := by
  have hh (j : Fin (halfStep stock.ksBits)) :
      Five.valueAt (Direct.digit i r x) j.val = Five.valueAt (Direct.digit i r y) j.val := by
    have hu : marks x (singleRow i r j 1) = marks y (singleRow i r j 1) := h ((i,r),j)
    rw [signed_slot,signed_slot] at hu
    have hl := Five.sign_bound (Direct.digit i r x) j.val
    have hr := Five.sign_bound (Direct.digit i r y) j.val
    generalize Five.valueAt (Direct.digit i r x) j.val = a at *
    generalize Five.valueAt (Direct.digit i r y) j.val = b at *
    rw [abs_le] at hl hr
    rw [ZMod.intCast_eq_intCast_iff] at hu
    norm_num [Int.ModEq] at hu
    omega
  have h₀ : Five.valueAt (Direct.digit i r x) 0 = Five.valueAt (Direct.digit i r y) 0 :=
    hh ⟨0,by decide⟩
  have h₁ : Five.valueAt (Direct.digit i r x) 1 = Five.valueAt (Direct.digit i r y) 1 :=
    hh ⟨1,by decide⟩
  rw [Five.decode x i r,Five.decode y i r,h₀,h₁]


theorem equal_marks (x y : Cipher) (h : ∀ j, marks x (col j) = marks y (col j)) :
    marks x = marks y := by
  have he (i : Suffix) (r : Fin stock.ksRows) :
      ksDigit stock (x (some (rear i))).toNat r = ksDigit stock (y (some (rear i))).toNat r :=
    equal_digit x y h i r
  funext d
  simp only [marks,coeff,he]

theorem coordinates (cs : List Cipher) :
    ∃ U : Finset Col, U.card ≤ cs.length ∧
      ∀ x y, ¬ Stride.Shiftable ⟨cs,x⟩ → ¬ Stride.Shiftable ⟨cs,y⟩ →
        (∀ j ∈ U, marks x (col j) = marks y (col j)) → marks x = marks y := by
  let _ : Nonempty Col := ⟨((⟨0,by decide⟩,⟨0,by decide⟩),⟨0,by decide⟩)⟩
  obtain ⟨U,hU,h⟩ := select cs [] col (fun _ => by simp [nullOn])
  refine ⟨U,hU,fun x y hx hy he => equal_marks x y fun j => sub_eq_zero.mp ?_⟩
  apply h (fun d => marks x d - marks y d) _ _ _ j
  · intro d e u
    dsimp only
    rw [Signed.marks_adjust,Signed.marks_adjust]
    ring
  · intro d _ hd
    rw [Signed.vanishes cs x hx d hd,Signed.vanishes cs y hy d hd,sub_zero]
  exact fun k hk => sub_eq_zero.mpr (he k hk)

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
