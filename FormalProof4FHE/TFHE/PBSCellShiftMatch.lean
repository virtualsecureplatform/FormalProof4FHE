module
public import FormalProof4FHE.TFHE.PBSCellShiftWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open AngleCount (matchAt hits thin)
set_option exponentiation.threshold 20000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (q : Trial)
    (J : Vector → Index) (i : Index)
variable {A : Poly → Prop} {c : ℝ} (ha : AngleCount.Test A c)

abbrev last : RoundIdx := ⟨629,by decide⟩

def persist (A : Poly → Prop) (u : Vector) (R : RingTape) :=
  A (diffMask (refTrial s t r u i) q R last.val) ∧
    matchAt s t r i q R last u

theorem common_row (A : Poly → Prop) :
    (𝔼 u, 𝔼 R, flag (persist s t r q i A u R)) ≤ hits s t r i q A last.val / 2048 := by
  have ht := Finset.expect_le_expect (s := Finset.univ) fun R _ =>
      thin s t r i q R last (fun x => A (x false - q.state R last.val false))
  rw [← Finset.expect_div,Finset.expect_comm (f := fun R v =>
    flag (A ((refTrial s t r v i).state R last.val false - q.state R last.val false))),
    Finset.expect_comm (f := fun R v => flag
      (A ((refTrial s t r v i).state R last.val false - q.state R last.val false) ∧
        matchAt s t r i q R last v))] at ht
  exact ht

def earlier (c : ℝ) := 1/2^6919 + 2048/2047*(c + 1/2^8169)

include ha in
theorem before (hc : ∀ v, Common (refTrial s t r v i) q) :
    hits s t r i q A last.val ≤ earlier c := by
  have he := AngleCount.geometric (a := hits s t r i q A) (add_nonneg ha.nonneg (by positivity))
    (fun k => AngleCount.recur s t r i q k ha hc) last.val (by decide)
  have hh : (2048:ℝ)^last.val = 2^6919 := by
    rw [show (2048:ℝ) = 2^11 by norm_num,← pow_mul]
    rfl
  refine he.trans (add_le_add ?_ le_rfl)
  rw [hh]
  exact div_le_div_of_nonneg_right (AngleCount.unit s t r i q A _) (by positivity)
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
