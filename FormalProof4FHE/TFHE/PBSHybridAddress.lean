module
public import FormalProof4FHE.TFHE.PBSHybridSilent
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

variable (os : List Op) (o : Op)
variable (z y : Frame)
variable (m : Inputs (n+1))

theorem pick_blend (i : ℕ) (a : Secret) (R : RingTape) (W : SwitchMasks) (r u : RowWords) :
    picked t bits os i z (a,R,W,blend r u) m = picked t bits os i z (a,R,0,r) m := by
  have he : Merge.result t (a,R,W,blend r u) z = Merge.result t (a,R,0,r) z :=
    candidate_blend (secret a) t R r u (.gate (.leaf 0) (.leaf 0)) (Merge.representative z.2) z.1
  simp only [picked,he]

def raised (u : ℕ) (a : Merge.Key) :=
  Merge.warning a.1 a.2.1 (ask t bits os o z y a m) u a.2.2

theorem address (u : ℕ) :
    (μ).real (Set.ofPred (raised t bits os o z y m u)) ≤ Address.bill u := by
  rw [Merge.keys,Coupled.mean_left (History.law rows) (fun k w => raised t bits os o z y m u (k,w))]
  refine le_trans ?_ (Address.average u)
  refine Finset.expect_le_expect fun a _ => ?_
  apply Gates.average _ _ (Address.price_nonneg _ _)
  intro R
  rw [← (Merge.unroll rows).hasLaw.measureReal_eq
    (p := fun p => raised t bits os o z y m u (a,R,p)) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (Address.price_nonneg _ _)
  intro r
  simp only [raised,ask,pick_blend]
  exact Merge.charge rows t a R (ask t bits os o z y (a,R,0,r) m) u r
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
