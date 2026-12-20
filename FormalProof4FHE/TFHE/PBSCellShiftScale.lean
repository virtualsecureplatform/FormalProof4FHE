module
public import FormalProof4FHE.TFHE.PBSCellShiftGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Smooth
abbrev Noise := Suffix → Fin 22136
def volume : ℝ := (284280/4294967296)^394

def spread (d : Noise) : Space := fun i => ⟨(d i).val,by omega⟩

theorem pushed (b : Bool) (x : Space) (d : Noise) (i : Suffix) :
    (((Folded.scale b x + spread d) i).val:ℤ) ≡ factor b * (x i).val + (d i).val [ZMOD 2^32] := by
  simp only [Pi.add_apply,Folded.scale,spread,Fin.val_add,Fin.val_intCast,
    Int.natCast_emod,Int.natCast_add]
  norm_num [Int.ModEq,Word]
  omega

theorem injective : Function.Injective spread := by
  intro d e h
  funext i
  exact Fin.ext (congrArg (fun w : Word => w.val) (congrFun h i))

def point (b : Bool) (x : Stored) (d : Noise) :=
  Folded.scale b (suffix (extractCipher x)) + spread d

theorem read (b : Bool) (x : Stored) (d : Noise) (i : Suffix) :
    ((point b x d i).val:ℤ) ≡ factor b * -x false (ix i) + (d i).val [ZMOD 2^32] :=
  (pushed _ _ _ _).trans (((extract_at x i).mul_left _).add_right _)

theorem at_shift (b : Bool) (x y : Stored) (d e : Noise)
    (h : point b x d = point b y e) :
    region b (fun i => (e i).val) (x false - y false) := by
  intro i
  have he := (read b y e i).symm
  rw [← h] at he
  refine ⟨(d i).val,by omega,by omega,?_⟩
  rw [Pi.sub_apply]
  have hh := (he.trans (read b x d i)).sub_right (factor b * -x false (ix i))
  ring_nf at hh ⊢
  exact hh

theorem one_offset (b : Bool) (x y : Stored) (e : Noise) :
    (𝔼 d, flag (point b x d = point b y e)) ≤
    (1/(Fintype.card Noise:ℝ)) * flag (region b (fun i => (e i).val) (x false - y false)) := by
  by_cases h : region b (fun i => (e i).val) (x false - y false)
  · rw [flag_true h,mul_one]
    exact Five.unique_bound _ fun _ _ hp hq => injective (add_left_cancel (hp.trans hq.symm))
  rw [flag_false h,mul_zero]
  apply Finset.expect_le Finset.univ_nonempty
  exact fun d _ => le_of_eq (flag_false fun hu => h (at_shift b x y d e hu))
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
