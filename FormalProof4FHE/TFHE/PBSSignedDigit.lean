module
public import FormalProof4FHE.TFHE.PBSCrossExample
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

abbrev Residue := ZMod 4
abbrev Fingerprint := Direction → Residue
def residue : Z →+* Residue := ZMod.castHom (show 4 ∣ 65536 by decide) _
def marks (x : Cipher) : Fingerprint := fun d => residue (coeff x d)

theorem marks_adjust (x : Cipher) (d e : Direction) (a : Z) :
    marks x (History.adjust d e a) = marks x d + residue a * marks x e := by
  simp only [marks,linear,map_add,map_mul]

theorem signed_slot (x : Cipher) (i : Suffix) (r : Fin stock.ksRows)
    (j : Fin (halfStep stock.ksBits)) :
    marks x (singleRow i r j 1) = (Five.valueAt (Direct.digit i r x) j.val:Residue) := by
  rw [marks,single_eq,Five.valueAt]
  split <;> simp

theorem same_digit (x y : Cipher) (h : marks x = marks y) (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r x = Direct.digit i r y := by
  have hh (j : Fin (halfStep stock.ksBits)) :
      Five.valueAt (Direct.digit i r x) j.val = Five.valueAt (Direct.digit i r y) j.val := by
    have hu := congrFun h (singleRow i r j 1)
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

theorem same_word (x y : Cipher) (h : marks x = marks y) (i : Suffix) :
    small 262144 (Five.word i x - Five.word i y) := by
  have he : expandedWord (Five.word i x) 2 7 = expandedWord (Five.word i y) 2 7 := by
    rw [←signedDigit_sum,←signedDigit_sum]
    exact Finset.sum_congr rfl fun r _ => congrArg (· * Words.gadget 2 7 r) (same_digit x y h i r)
  have hh := (Five.residual (Five.word i x)).add (Five.residual (Five.word i y)).neg
  rw [he] at hh
  refine hh.of_eq ?_ (by decide)
  apply congrArg (fun z : ℤ => z % 2^32)
  ring

def nearAll (reuse : Bool) (x : Poly) := ∀ i, small 262144 (factor reuse * x (ix i))

theorem observed_gap (reuse : Bool) (a : Cipher) (x y : Stored)
    (h : marks (Fiber.response reuse a x) = marks (Fiber.response reuse a y)) :
    nearAll reuse (x false - y false) := by
  intro i
  exact (same_word _ _ h (rearAt i)).of_eq (output_difference reuse a x y i).symm le_rfl

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
