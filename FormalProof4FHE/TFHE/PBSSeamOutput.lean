module
public import FormalProof4FHE.TFHE.PBSSeamBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) (p : Z)
local notation "Cell" => Fin 2048
local notation "Y" => Fin 2048 × Merge.Off

section
variable (t : Twiddles) (r : RowWords) (R : RingTape)

/-- Simultaneously charge the full switched vector and its starting cell.
Both the signed phase and the ring table are fixed throughout the count. -/
theorem compare (P : Smooth.Space → Prop) :
    (𝔼 u, flag (P (Smooth.sample s t r (Scalar.sample s p u).1 R u))) ≤
    (1/8) * ∑ i : Cell, 𝔼 u, flag (P (Smooth.sample s t r i R u)) := by
  let F := fun y : Y => flag (P (Smooth.sample s t r y.1 R (pick s y.2)))
  have he (i : Cell) (u : Vector) : F (i,bins u) = flag (P (Smooth.sample s t r i R u)) := by
    change flag (P (Smooth.suffix (Layer.output s t r _ i R))) = _
    rw [output s t r R _ (bins_pick s _)]
    rfl
  have hu (u) : F (frame s p u) = flag (P (Smooth.sample s t r (Scalar.sample s p u).1 R u)) :=
    he _ _
  have hv (i) : (𝔼 a, F (i,a)) = (𝔼 u, flag (P (Smooth.sample s t r i R u))) := by
    rw [←uniform s (fun a => F (i,a))]
    simp only [he]
  have ht := finite s p F (fun _ => flag_nonneg _)
  simpa only [hu,hv] using ht
end
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
