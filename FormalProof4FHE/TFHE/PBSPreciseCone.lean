module
public import FormalProof4FHE.TFHE.PBSPreciseLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem local72 (os : List Op) (o : Op) (h : (Cone.distinct n (o::os)).length ≤ 596) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤ 938/2^50 := by
  obtain ⟨ps,p,hp,hl,he⟩ := Chronology.reduce n 72 os o
  have hb := Chronology.rank_bound bits rows t (p::ps) hp
  have hu := (measureReal_mono (s₁ := Set.ofPred (Signed.interrupted bits t (p::ps)))
    (fun v hv =>
    show Fiber.broke bits t (p::ps) v from fun hi => hv (Mirror.shifts t _ _ _ _ hi))).trans hb
  refine (measureReal_mono (fun v hv => he bits t v hv)).trans
    ((via_shift bits rows t ps p hu).trans ?_)
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (hl.trans h)
  norm_num at ht ⊢
  linarith only [ht]

theorem via_pivot (os : List Op) (o : Op) (h : Pivot.fits n os (ordered o)) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤ 542/2^50 := by
  have hu := (Pivot.missing_bound bits rows t os o h).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Pivot.units_le _ h.1)) (by positivity))
  exact (local_bound bits rows t os o hu).trans (by norm_num)

def fits (n : ℕ) (os : List Op) (o : Op) :=
  Pivot.fits n os (ordered o) ∨ (Cone.distinct n (o::os)).length ≤ 596

theorem fit72 (os : List Op) (o : Op) (h : fits n os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤ 938/2^50 := by
  rcases h with hp|hd
  · exact (via_pivot bits rows t os o hp).trans (by norm_num)
  exact local72 bits rows t os o hd

theorem cone72 (os : List Op) (o : Op)
    (h : fits n (Cone.code n os o) (Cone.root n os o)) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 72 bits t os o)) ≤ 938/2^50 :=
  (measureReal_mono fun v hv => (Coupled.cone_eq 72 bits t os o v).mpr hv).trans
    (fit72 bits rows t _ _ h)
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
