module
public import FormalProof4FHE.TFHE.PBSPairedFork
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
  {a b c u : ℝ} {d : ℕ} (key : K → Merge.Key)
  (law : HasLaw key (Merge.keys rows) μ)

def bad (w : K × X × Y) :=
  (P w.1 w.2.1 ∧ Q w.1 w.2.2) ∧
    reject t i j d (f w.1 w.2.1,g w.1 w.2.2) (key w.1)

include law in
theorem join (rate : Dyadic.Rate) (n : ℕ) (hn : n ≤ 1003)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ u) (hr : a*b*c ≤ u^3)
    (hf : Merge.moment μ ν P f ≤ a)
    (hg : Merge.moment μ ρ Q g ≤ b)
    (h : bill d rate n ≤ c) :
    (μ.prod (ν.prod ρ)).real (Set.ofPred (bad P Q f g t i j (d := d) key)) ≤ u := by
  refine fork μ ν ρ P Q f g (fun k p => reject t i j d p (key k))
    ha hb hc ht hr hf hg ?_
  refine le_trans ?_ ((pair rows t i j d rate n hn).trans h)
  apply Finset.expect_le_expect
  intro p _
  exact (law.measureReal_eq (p := reject t i j d p) ((Set.to_countable _).measurableSet)).le
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
