module
public import FormalProof4FHE.TFHE.PBSTritPoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Padded (Extra fill stable real past rejected decide_once)
variable {m : ℕ} {ρ : Type} [Fintype ρ]
variable {α : Fin m → Type} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
variable (v : Exposure.Trace ρ) (F : (j : Fin m) → Exposure.Cell → RingTape → α j → Space)
variable (j : Fin m)
variable (R : RingTape) (P : Extra α × ρ → Space → Prop)
variable {β : Type} [Fintype β] (J : Exposure.Cell → RingTape → β → Space)
/- Evaluate the original comparison on the equivalence closure of
the test on admitted prefixes. This avoids inferring the guard from
the observed vertex values. -/
omit [∀ j, Nonempty (α j)] in
theorem accepted (h : Seam.offers v j J) (hp : Padded.stable v F j R P) :
    (𝔼 w, flag (v.ok R w.2 j ∧ P w ((fill v F).get R w j))) ≤
    (1/8)*∑ i, 𝔼 w, 𝔼 u, flag (v.ok R w.2 j ∧ P w (J i R u)) := by
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  rw [←Finset.expect_sum_comm,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  let Q := fun z y => ∃ z', v.ok R z' j ∧ (∀ a < j.val, v.get R z a = v.get R z' a) ∧ P (x,z') y
  have hv : ∀ z z' y, (∀ a < j.val, v.get R z a = v.get R z' a) → Q z y → Q z' y := by
    rintro z z' y hg ⟨z₀,h₀,he,hp⟩
    exact ⟨z₀,h₀,fun a ha => (hg _ ha).symm.trans (he _ ha),hp⟩
  refine le_trans ?_ ((h R Q hv).trans ?_)
  · refine Finset.expect_le_expect fun z _ => monoFlag ?_
    rintro ⟨ha,hb⟩
    rw [Padded.real v F j R x z ha] at hb
    exact ⟨ha,z,ha,fun _ _ => rfl,hb⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun z _ =>
    Finset.expect_le_expect fun u _ => monoFlag ?_
  rintro ⟨ha,z',hb,he,hp'⟩
  exact ⟨ha,hp _ _ _ (Padded.past v F j R x z' z hb ha (fun a h => (he a h).symm)) hp'⟩
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
