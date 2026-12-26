module
public import FormalProof4FHE.TFHE.PBSRevisitRotation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame)
open Mirror (raised accepted selected)
open Address (LowFields)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame) (k : Secret)
    (n : ℕ) (i : Bool)
local notation "S" => secret k
local notation "A" => root t z k
set_option exponentiation.threshold 8192

variable {c : ℝ} (L : Margin.Limit 55 c)

def incident (a : Key) := ActiveKey (secret a.1) ∧ charged t z a.1 n i a.2

include L in
theorem priced : (Merge.keys rows).real (Set.ofPred (incident t z n i)) ≤
    2^23 * Address.bill 45 + c := by
  have he : (Merge.keys rows).real (Set.ofPred (incident t z n i)) =
      𝔼 k, (law rows).real {w | incident t z n i (k,w)} :=
    Coupled.mean_left _ (fun k w => incident t z n i (k,w))
  rw [he]
  refine le_trans ?_ (Margin.average L 45)
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases ha : ActiveKey (secret k)
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (gate rows t z k n i L ha)
    exact fun _ h => h.2
  have hf : {w | incident t z n i (k,w)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => ha h.1
  rw [hf,measureReal_empty]
  exact Margin.key_nonneg L k 45

theorem small :
    (Merge.keys rows).real (Set.ofPred (incident t z n i)) ≤ 1/2^106 := by
  obtain ⟨L⟩ := Compensated.at55.certified
  refine (priced rows t z n i L).trans ((add_le_add Mirror.address55 le_rfl).trans ?_)
  change 1/(2:ℝ)^107 + ((41148/2^141:ℚ):ℝ) ≤ _
  norm_num

def heavy (a : Key) := Spectral.heavy (secret a.1) a.2.1

theorem heavy_le : (Merge.keys rows).real (Set.ofPred heavy) ≤ 1/2^896 := by
  apply Gates.average _ _ (by positivity)
  exact fun k => Spectral.heavy_bound rows (secret k)
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
