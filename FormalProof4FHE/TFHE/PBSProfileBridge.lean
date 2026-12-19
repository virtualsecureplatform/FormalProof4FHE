module
public import FormalProof4FHE.TFHE.PBSProfilePrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
variable {Ω Ξ Y : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Countable Ξ]
    [Fintype Y] (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : List Step) (P : Step → Ω → Prop) (f : Step → Ω → Y) (g : Step → Ξ → Y)
    (B : Y → Prop)
local notation "M" => tally (hits μ P f) L
local notation "Q" => tally (allHits ν g) L

theorem compare {k b : ℝ} (hk : 0 ≤ k) (hb : ∀ j, ν.real {w | B (g j w)} ≤ b) :
    μ.real (Set.ofPred (seen L P f B)) ≤
      k * (L.length * b) + excess M Q k :=
  (covered μ L P f B).trans ((price B M Q k).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (all ν L g B hb) hk) _))

theorem moment {k b : ℝ} (hk : 0 < k) (hb : ∀ j, ν.real {w | B (g j w)} ≤ b)
    (hs : ∀ j y, allHits ν g j y = 0 → hits μ P f j y = 0) :
    μ.real (Set.ofPred (seen L P f B)) ≤ k * (L.length * b) + pairs M Q / (4*k) := by
  have hq : ∀ j y, 0 ≤ allHits ν g j y := fun _ _ => measureReal_nonneg
  exact (compare μ ν L P f g B hk.le hb).trans (add_le_add_right
    (square M Q hk (tally_nonneg _ hq _) (support _ _ hq hs _)) _)

theorem power {a b : ℕ} (hb : ∀ j, ν.real {w | B (g j w)} ≤ 1/2^b)
    (hs : ∀ j y, allHits ν g j y = 0 → hits μ P f j y = 0)
    (h : pairs M Q * 2^(2*a) ≤ L.length * 2^b) :
    μ.real (Set.ofPred (seen L P f B)) ≤ L.length * (1/2^a) := by
  let k : ℝ := 2^b / (2*2^a)
  refine (moment μ ν L P f g B (by unfold k;positivity : 0 < k) hb hs).trans ?_
  unfold k
  rw [mul_comm 2 a,pow_mul] at h
  field_simp
  linarith only [h]
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
