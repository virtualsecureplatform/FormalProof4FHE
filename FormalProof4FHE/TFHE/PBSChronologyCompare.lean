module
public import FormalProof4FHE.TFHE.PBSChronologyInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {ρ α : Type} [Fintype ρ] [Fintype α] [Nonempty α]
variable (v : Exposure.Trace ρ) (a : ℕ) (F : Cell → α → Space) (R : RingTape)
variable (π : α → Equiv.Perm ρ) (σ : ρ → Equiv.Perm α)

/-- Reindex the existing uniform masks. The comparison uses an
unconditional sum with the actual prefix guard on both sides. -/
theorem compare
    (h : ∀ z u, v.ok R (π u z) a → v.ok R z a ∧
      (∀ j < a, v.get R (π u z) j = v.get R z j) ∧
      ∃ i, v.get R (π u z) a = F i (σ z u))
    (P : ρ → Space → Prop)
    (hp : ∀ z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P z x → P z' x) :
    (𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a))) ≤
      ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P z (F i u)) := by
  let B (z) (u) := ∑ i, flag (v.ok R z a ∧ P z (F i u))
  have ht : (𝔼 z, 𝔼 u, flag (v.ok R (π u z) a ∧ P (π u z) (v.get R (π u z) a))) =
      𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a)) := by
    rw [Finset.expect_comm]
    have ht (u : α) : (𝔼 z, flag (v.ok R (π u z) a ∧ P (π u z) (v.get R (π u z) a))) =
        𝔼 z, flag (v.ok R z a ∧ P z (v.get R z a)) :=
      Fintype.expect_equiv (π u) _ _ fun _ => rfl
    simp only [ht,Fintype.expect_const]
  rw [← ht,← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro z _
  rw [← Finset.expect_sum_comm]
  refine le_trans ?_ (Fintype.expect_equiv (σ z) (fun u => B z (σ z u)) (B z) (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  refine le_trans (monoFlag ?_) (union_flags _)
  intro hu
  obtain ⟨hv,he,i,hi⟩ := h z u hu.1
  exact ⟨i,hv,hi ▸ hp _ _ _ he hu.2⟩
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
