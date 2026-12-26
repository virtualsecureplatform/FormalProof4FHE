module
public import FormalProof4FHE.TFHE.PBSFourStepStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Circuit
open Circuit.Radius (missed base)
set_option exponentiation.threshold 8192
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem outputs (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2514) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure bits t os)) ≤
      os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    (used40 bits rows t os h hn)

theorem self55 (b : Fin 1 → Bool) (m : ℕ) (hm : m ≤ 2514) :
    (stockLaw rows 1).real (Set.ofPred (Radius.outputFailure b t (chain m))) ≤
      m * (1/2^40) := by
  simpa only [chain,List.length_replicate] using outputs b rows t _
    (Fiber.self_linked m) (by simpa [chain] using hm)

theorem self_local (b : Fin 1 → Bool) (m : ℕ) (hm : m < 2502) :
    (stockLaw rows 1).real (Set.ofPred (miss 55 b t (chain m) (0,0))) ≤ 1/2^40 := by
  have h := Fiber.self_linked (m+1)
  rw [chain_step] at h
  exact local55 b rows t (chain m) (0,0) h (by simpa [chain] using hm)

theorem cone_local (os : List Op) (o : Op) (h : Fiber.linked (Cone.schedule n os o))
    (hn : (Cone.schedule n os o).length ≤ 2502) :
    (stockLaw rows (n+1)).real (Set.ofPred (miss 55 bits t os o)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => (miss_cone bits t os o v).mpr hv).trans
    (local55 bits rows t _ _ h hn)

/-- Each new gate reads the two latest registers. -/
def adjacent (m : ℕ) : List Op := List.replicate m (0,1)

theorem linked_adjacent (m : ℕ) : Fiber.linked (adjacent m) := by
  induction m with
  | zero => exact trivial
  | succ m ih =>
    rw [adjacent,List.replicate_succ]
    exact ⟨.inr (.inl rfl),ih⟩

theorem adjacent55 (b : Fin 2 → Bool) (m : ℕ) (hm : m ≤ 2514) :
    (stockLaw rows 2).real (Set.ofPred (Radius.outputFailure b t (adjacent m))) ≤
      m * (1/2^40) := by
  simpa only [adjacent,List.length_replicate] using outputs b rows t _
    (linked_adjacent m) (by simpa [adjacent] using hm)

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
