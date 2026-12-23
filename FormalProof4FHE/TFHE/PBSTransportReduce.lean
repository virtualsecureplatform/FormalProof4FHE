module
public import FormalProof4FHE.TFHE.PBSTransportBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {Ω Y U : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [Fintype Y] [Fintype U] (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → Prop) (v : Ω → U) (g : Ω → U → Y)
local notation "obs" => (fun x => g x (v x))

def dominated (k : ℝ) := ∀ y, mass μ P obs y ≤ k * target μ g y

omit [MeasurableSingletonClass Ω] [Countable Ω] [IsFiniteMeasure μ] in
theorem exact_iff (k : ℝ) : extra μ P v g k = 0 ↔ dominated μ P v g k := by
  constructor
  · intro h y
    have he : max (mass μ P obs y - k * target μ g y) 0 ≤ extra μ P v g k :=
      Finset.single_le_sum (f := fun i => max (mass μ P obs i - k * target μ g i) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ y)
    exact sub_nonpos.mp ((le_max_left _ _).trans (he.trans h.le))
  exact fun h => Finset.sum_eq_zero fun i _ =>
    max_eq_right (sub_nonpos.mpr (h i))

/-- Discard a proved comparison on a part of the sample space and
count the remainder with its original probability, including key generation. -/
theorem reduce (k : ℝ) (h : dominated μ P v g k) (E : Ω → Prop) :
    extra μ E v g k ≤ μ.real {x | E x ∧ ¬P x} := by
  rw [partition μ (fun x => E x ∧ ¬P x) obs]
  refine Finset.sum_le_sum fun y _ => max_le (sub_le_iff_le_add'.mpr ?_) measureReal_nonneg
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add_left (h y) _))
  refine measureReal_mono ?_
  exact fun x hx => or_iff_not_imp_left.mpr fun hn =>
    ⟨⟨hx.1,fun hp => hn ⟨hp,hx.2⟩⟩,hx.2⟩

omit [MeasurableSingletonClass Ω] [Countable Ω] [IsFiniteMeasure μ] [Fintype Y] in
theorem grow {k l : ℝ} (h : dominated μ P v g k) (hl : k ≤ l) : dominated μ P v g l :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right hl
    (Finset.expect_nonneg fun _ _ => measureReal_nonneg))

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
