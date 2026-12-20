module
public import FormalProof4FHE.TFHE.PBSShuffleSumSelect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {X S Y : Type} [Fintype X] [Fintype S] (sample : S → X → Y) (state : Y → S)
open PhaseSum (walk weight regular)
variable (label : Y → B) {e : ℝ} (hr : regular sample label e) (he : 0 ≤ e)
variable {Q : Type} (v : Q → B → A)
variable [Nonempty X]

include hr he in
/-- Two copies of each selected increment suffice in any order. Only
translations of the terminal function are permuted. The order of the
phase transitions and of all unselected increments stays fixed. -/
theorem bound (L : List Q) {r M : ℕ} (W : Fin r → Q)
    (hl : (List.ofFn W ++ List.ofFn W).Subperm L) (hm : fibres (v ∘ W) M)
    (s : S) (z u : A) :
    weight sample state (increments label v L) s z u ≤
      PhaseSum.cost e (Fintype.card S) r M := by
  have hf : forces ((List.ofFn W ++ List.ofFn W).map v) (fun a => flag (a = u)) M := by
    rw [List.map_append,List.map_ofFn]
    exact force_pair (v ∘ W) hm u
  have hs := shuffled sample state label hr he v hl _ (Nat.cast_nonneg M) _ hf s z
  rw [List.length_append,List.length_ofFn,←two_mul,pow_mul,Real.sq_sqrt (by positivity)] at hs
  exact hs
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
