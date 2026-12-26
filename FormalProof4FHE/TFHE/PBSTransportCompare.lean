module
public import FormalProof4FHE.TFHE.PBSTransportExcess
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

variable (H : Ω → Prop) (Q : Ω → U → Prop)
  (hp : ∀ x, H x → P x)
  (hq : ∀ x z u, H x → g x (v x) = g z u → Q z u)

include hp hq in
omit [MeasurableSingletonClass Ω] [Countable Ω] [Fintype Y] in
theorem one (k : ℝ) (hk : 0 ≤ k) (y : Y) :
    mass μ H obs y ≤ k * (𝔼 u, mass μ (fun z => Q z u) (fun z => g z u) y) +
      max (mass μ P obs y - k * target μ g y) 0 := by
  by_cases h : ∃ x, H x ∧ g x (v x) = y
  · obtain ⟨x,hx,rfl⟩ := h
    have hh : target μ g (g x (v x)) ≤
        𝔼 u, mass μ (fun z => Q z u) (fun z => g z u) (g x (v x)) := by
      refine Finset.expect_le_expect fun u _ => measureReal_mono ?_
      exact fun z hz => ⟨hq x z u hx (Eq.symm hz),hz⟩
    have he : mass μ H obs (g x (v x)) ≤ mass μ P obs (g x (v x)) :=
      measureReal_mono fun z hz => ⟨hp z hz.1,hz.2⟩
    refine he.trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hh hk)
      (le_max_left _ _)))
    exact le_of_eq (by ring)
  have he : {x | H x ∧ g x (v x) = y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩
  rw [mass,he,measureReal_empty]
  exact add_nonneg (mul_nonneg hk (Finset.expect_nonneg fun _ _ => measureReal_nonneg))
    (le_max_right _ _)

include hp hq in
/-- The reference only replaces one observable. Its other inputs
and the actual selection may use all the primitive draws. -/
theorem compare (k : ℝ) (hk : 0 ≤ k) :
    μ.real (Set.ofPred H) ≤ k * (𝔼 u, μ.real {z | Q z u}) + extra μ P v g k := by
  have he (u) : μ.real {z | Q z u} = ∑ y, mass μ (fun z => Q z u) (fun z => g z u) y :=
    partition μ (fun z => Q z u) _
  rw [partition μ H obs]
  simp only [he,Finset.expect_sum_comm,Finset.mul_sum,extra,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => one μ P v g H Q hp hq k hk y

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
