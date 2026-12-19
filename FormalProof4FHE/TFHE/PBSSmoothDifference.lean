module
public import FormalProof4FHE.TFHE.PBSSmoothCard
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
theorem shift (x y : Cipher) (d e : Offset) (h : suffix x + widen d = suffix y + widen e)
    (i : Suffix) :
    Layer.rearWord x (rearAt i) + (d i).val ≡ Layer.rearWord y (rearAt i) + (e i).val [ZMOD 2^32] := by
  have hh := congrArg Fin.val (congrFun h i)
  simp only [Pi.add_apply,Fin.val_add] at hh
  have he := congrArg (fun z : ℕ => (z:ℤ)) hh
  rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_add,Int.natCast_add] at he
  exact he

theorem from_extract (x y : Stored) (d e : Offset)
    (h : suffix (extractCipher x) + widen d = suffix (extractCipher y) + widen e) :
    box (fun i => (e i).val) (x false - y false) := by
  intro i
  have hh := Smooth.shift _ _ d e h i
  have hu := (((extract_at x i).symm.add_right _).trans hh).trans ((extract_at y i).add_right _)
  refine ⟨(d i).val,by omega,by omega,?_⟩
  rw [Pi.sub_apply]
  rw [show x false (ix i) - y false (ix i) + (e i).val =
    -y false (ix i) + (e i).val + x false (ix i) by ring]
  refine (hu.symm.add_right _).trans ?_
  rw [show -x false (ix i) + (d i).val + x false (ix i) = ((d i).val:ℤ) by ring]

theorem one_offset (x y : Stored) (e : Offset) :
    (𝔼 d, flag (suffix (extractCipher x) + widen d = suffix (extractCipher y) + widen e)) ≤
    (1/(Fintype.card Offset:ℝ)) * flag (box (fun i => (e i).val) (x false - y false)) := by
  by_cases h : box (fun i => (e i).val) (x false - y false)
  · rw [flag_true h,mul_one]
    exact Five.unique_bound _ fun _ _ hp hq => Smooth.injective (add_left_cancel (hp.trans hq.symm))
  rw [flag_false h,mul_zero]
  apply Finset.expect_le Finset.univ_nonempty
  exact fun d _ => le_of_eq (flag_false fun hu => h (from_extract x y d e hu))
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
