module
public import FormalProof4FHE.TFHE.PBSTwoWeightsPoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable (w : Weight)
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length

def risk := Hybrid.mean rows fun a : Hybrid.Base n =>
  𝔼 u, flag (heavy w (issued t a.1 (Hybrid.input bits a) os.reverse u))

variable (d : ℕ) {p q : ℕ}
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

/-- The threshold is chosen on the realized comparison record.
There is no hypothesis on the wiring or on the rank of that record. -/
theorem arbitrary (H : Hybrid.Budget d p q) :
    P ≤ G * (1/2^p) + risk w rows bits t os + 1/2^47 := by
  rw [Hybrid.experiment t d bits rows H.low os]
  unfold Hybrid.tailMean
  simp only [Hybrid.tailRisk,Hybrid.weight,logic]
  refine (Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    point w t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os)).trans ?_
  rw [Hybrid.mean_add,Hybrid.mean_add,Logged.normalized]
  exact add_le_add (add_le_add (Logged.loss_bound t d bits rows H os) le_rfl) le_rfl

local notation "M" => List.length (Cone.distinct n os)

theorem compact (H : Hybrid.Budget d p q) :
    P ≤ M * (1/2^p) + risk w rows bits t (Cone.distinct n os) + 1/2^47 :=
  (measureReal_mono (Profile.compact bits t H.low os)).trans
    (arbitrary w rows bits t _ d H)
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
