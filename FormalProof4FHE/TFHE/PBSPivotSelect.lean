module
public import FormalProof4FHE.TFHE.PBSPivotDivide
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Elimination chooses actual table coordinates. The zero condition
is exact in Z/65536 even though we observe responses only modulo four. -/
theorem select (cs : List Cipher) (priorRows : List Cipher)
    (B : ι → Direction) (hb : ∀ j, nullOn priorRows (B j)) :
    ∃ U : Finset ι, U.card ≤ cs.length ∧ ∀ f, Signed.fourLinear f →
      (∀ d, nullOn priorRows d → nullOn cs d → f d = 0) →
      (∀ j ∈ U, f (B j) = 0) → ∀ j, f (B j) = 0 := by
  classical
  induction cs generalizing B priorRows with
  | nil => exact ⟨∅,le_rfl,fun _ _ hz _ j => hz _ (hb _) (by simp [nullOn])⟩
  | cons a cs ih =>
    obtain ⟨i,hi⟩ := least (fun j => coeff a (B j))
    choose u hu using hi
    let E := fun j => History.adjust (B j) (B i) (-(u j))
    have he (j) : nullOn (a::priorRows) (E j) := by
      rw [nullOn,List.forall_mem_cons]
      exact ⟨by rw [show E j = History.adjust (B j) (B i) (-(u j)) from rfl,linear,hu j,neg_mul,add_neg_cancel],
        adjust_null (hb _) (hb _) _⟩
    obtain ⟨U,hU,hE⟩ := ih (a::priorRows) E he
    refine ⟨insert i U, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hU),
      fun f hf hz h j => ?_⟩
    have h0 := h i (Finset.mem_insert_self _ _)
    have ht (k) : f (E k) = f (B k) := by
      rw [show E k = History.adjust (B k) (B i) (-(u k)) from rfl,hf,h0,mul_zero,add_zero]
    rw [← ht]
    refine hE f hf ?_ ?_ j
    · intro d hd hc
      rw [nullOn,List.forall_mem_cons] at hd
      exact hz d hd.2 ((List.forall_mem_cons).mpr ⟨hd.1,hc⟩)
    intro k hk
    rw [ht]
    exact h k (Finset.mem_insert_of_mem hk)

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
