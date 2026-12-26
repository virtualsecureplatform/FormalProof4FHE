module
public import FormalProof4FHE.TFHE.PBSNibbleLow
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

/-- A response of valuation 0, 4, 8 or 12, in that order. -/
def scaled (i : Stage) (x : Z) := ∃ u : Z, IsUnit u ∧ x = 16^i.val * u

theorem digit (i : Stage) (a b : Digit) (z : Z)
    (h : (16:Z)^i.val * (liftDigit a - liftDigit b) = 16^(i.val+1) * z) : a = b := by
  rw [mul_sub] at h
  have he := congrArg Fin.val h
  simp only [Fin.val_sub,Fin.val_mul,liftDigit,Fin.val_natCast,pow_succ] at he
  apply Fin.ext
  fin_cases i <;> norm_num [Fin.val_mul] at he <;> omega

theorem cancel (i : Stage) (x : Z) (hx : scaled i x) (a b c : Digit)
    (z : Z) (h : x * (increment c a - increment c b) = 16^(i.val+1) * z) : a = b := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  apply add_left_cancel (a := c)
  apply digit i _ _ (z*v)
  unfold increment at h
  rw [sub_sub_sub_cancel_right] at h
  calc
    _ = 16^i.val * u * (liftDigit (c+a) - liftDigit (c+b)) * v := by
      rw [show ∀ w : Z, 16^i.val * u * w * v = 16^i.val * w * (u*v) from fun w => by ring,
        hv,mul_one]
    _ = _ := by rw [h,mul_assoc]

theorem higher {i j : Stage} (hne : i.val < j.val) {x : Z} (h : scaled j x) :
    (16:Z)^(i.val+1) ∣ x := by
  obtain ⟨u,_,he⟩ := h
  rw [he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hne) _
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
