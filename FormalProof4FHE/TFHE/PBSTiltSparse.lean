module
public import FormalProof4FHE.TFHE.PBSTiltBroad
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

namespace BodyGrid

theorem mgf {α : Type*} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f 256) (w : ℤ) (hw : |w| ≤ 1) (j : Index) :
    (𝔼 a, Real.exp (214272*((w:ℝ) * roundingError (f a j) 14 / 2^32))) ≤
      Real.exp (|(w:ℝ)| * (44/1000)) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Fin 64 => hg (fun _ => w * y.val)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ (upper_mgf w (g a j) hw)
  apply Finset.expect_le_expect
  intro y _
  obtain ⟨δ, hδ, hv⟩ := he y a j
  exact Real.exp_le_exp.mpr (upper_le 34 w (g a j) _ _ hw hδ y hv)

/-- Both signed LUT encodings and all their negacyclic shifts are
multiples of the last gadget spacing. -/
theorem initial (p : Trial) (k : RoundIdx) (j : Index) :
    roundingError (difference p.addr k (firstAcc p.lut p.addr) true j) 14 = 0 := by
  have h (i : Index) : firstAcc p.lut p.addr true i % 16384 = 0 := by
    simp only [firstAcc,store,Words.shift,Words.extend,sign,table,ite_true, encodeWord]
    split_ifs <;> norm_num
  rw [diff_eq, shiftDiff_apply, Pi.sub_apply, rot_apply, value]
  have hl := h ((position ((j.val:ℤ) - angle p.addr k)))
  have hr := h j
  norm_num [sign, roundingError, halfStep]
  split <;> omega

end BodyGrid

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
