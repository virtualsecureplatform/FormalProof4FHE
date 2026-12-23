module
public import FormalProof4FHE.TFHE.PBSMergeKeys
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable {K X : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  (μ : Measure K) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]

variable {Y : Type} [Fintype Y]

def gain (P : K → X → Prop) (f g : K → X → Y) :=
  (Fintype.card Y:ℝ) * (μ.prod (ν.prod ν)).real
    {w | together (P w.1) (g w.1) w.2 ∧ f w.1 w.2.1 ≠ f w.1 w.2.2}

/-- Keep the same key for both runs. A merged pair stays together under a
deterministic transition, so only previously separated pairs can add mass. -/
theorem step (P : K → X → Prop) (f g : K → X → Y)
    (h : ∀ k x z, f k x = f k z → g k x = g k z) :
    moment μ ν P g = moment μ ν P f + gain μ ν P f g := by
  let A := {w : K × X × X | together (P w.1) (f w.1) w.2}
  let B := {w : K × X × X | together (P w.1) (g w.1) w.2 ∧ f w.1 w.2.1 ≠ f w.1 w.2.2}
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2.2
  have he : {w : K × X × X | together (P w.1) (g w.1) w.2} = A ∪ B := by
    ext w
    constructor
    · intro hw
      by_cases e : f w.1 w.2.1 = f w.1 w.2.2
      · exact Or.inl ⟨hw.1,hw.2.1,e⟩
      exact Or.inr ⟨hw,e⟩
    rintro (ha|hb)
    · exact ⟨ha.1,ha.2.1,h _ _ _ ha.2.2⟩
    exact hb.1
  rw [moment,he,measureReal_union hd ((Set.to_countable _).measurableSet),mul_add]
  rfl

omit [Fintype K] [MeasurableSingletonClass K] [MeasurableSingletonClass X] [Countable X] in
theorem monotone (P Q : K → X → Prop) (f : K → X → Y) (h : ∀ k x, P k x → Q k x) :
    moment μ ν P f ≤ moment μ ν Q f := by
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
  exact fun _ hw => ⟨h _ _ hw.1,h _ _ hw.2.1,hw.2.2⟩

theorem by_depth (P : ℕ → K → X → Prop) (f : ℕ → K → X → Y)
    (hp : ∀ i k x, P (i+1) k x → P i k x)
    (hf : ∀ i k x z, f i k x = f i k z → f (i+1) k x = f (i+1) k z)
    (j : ℕ) :
    moment μ ν (P j) (f j) ≤ moment μ ν (P 0) (f 0) +
      ∑ i ∈ Finset.range j, gain μ ν (P (i+1)) (f i) (f (i+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [step μ ν (P (j+1)) (f j) _ (hf j),Finset.sum_range_succ,← add_assoc]
    exact add_le_add_left ((monotone μ ν _ _ (f j) (hp j)).trans ih) _
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
