module
public import FormalProof4FHE.TFHE.PBSPairedSchedule
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Frame)
variable {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  (μ : Measure K) [IsProbabilityMeasure μ]
  {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
  (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  (P : K → X → Prop) (Q : K → Y → Prop) (f : K → X → Frame) (g : K → Y → Frame)

variable (rows : RowLaws stock) (t : Twiddles) (i j : Bool)
  {a b u : ℝ} {d : ℕ} (key : K → Merge.Key)
  (law : HasLaw key (Merge.keys rows) μ)

include law in
theorem apply_join (hp : pays d a b u)
    (hf : Merge.moment μ ν P f ≤ a) (hg : Merge.moment μ ρ Q g ≤ b) :
    (μ.prod (ν.prod ρ)).real (Set.ofPred (bad P Q f g t i j (d := d) key)) ≤ u := by
  obtain ⟨ha,hb,ht,q,n,hn,hr⟩ := hp
  exact join μ ν ρ P Q f g rows t i j key law q n hn ha hb
    (by unfold bill Dyadic.bill;positivity) ht hr hf hg le_rfl
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
