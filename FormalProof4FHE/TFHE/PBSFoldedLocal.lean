module
public import FormalProof4FHE.TFHE.PBSFoldedStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
open Coupled (fault)
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- One selected gate with two accurate inputs. The probability
is joint and does not condition on earlier successes. -/
theorem local76 (os : List Op) (o : Op) (h : Fiber.linked (o::os))
    (hn : (o::os).length ≤ 5113) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 76 bits t os o)) ≤ 1/2^40 := by
  have he : overhead 5113 + 427/2^50 ≤ 1/2^40 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr he
  rw [Rat.cast_add,real_cost] at hc
  push_cast at hc
  have hr := (interrupted_bound bits rows t _ h (hn.trans (by decide))).trans (risk_mono hn)
  refine (RMS.via_shift bits rows t os o hr).trans (le_trans ?_ hc)
  simp only [Precise.initial,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (le_add_of_nonneg_left (by positivity)))

theorem joint70 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5111) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 70 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (q := RMS.use70) (r := 70) (d := 70) (k := 63)
    (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at he
  exact he

theorem joint69 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5103) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^42 := by
  have he := certified bits rows t (q := RMS.use69) (r := 72) (d := 69) (k := 65)
    (b := 1/2^42) (by decide +kernel) os hl hg
  push_cast at he
  exact he
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
