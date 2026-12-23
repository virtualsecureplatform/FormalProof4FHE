module
public import FormalProof4FHE.TFHE.PBSExposureSelf
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 4096
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α]
variable (v : Trace ρ) (a b : ℕ) (F : RingTape → α → Space)
  (P : RingTape → ρ → Space → Prop) (Q : RingTape → ρ → Space → Space → Space → Prop)

theorem first (hb : b < a)
    (hd : ∀ R z x x', P R z x → P R z x' → Q R z x x' (v.get R z b)) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F R u))) ^ 2 ≤
      𝔼 R, 𝔼 z, 𝔼 u, 𝔼 w, flag (v.ok R z b ∧ Q R z (F R u) (F R w) (v.get R z b)) := by
  refine (Smooth.square _).trans (Finset.expect_le_expect ?_)
  intro R _
  exact twins (fun z u => v.ok R z a ∧ P R z (F R u)) _
    (fun z u w h k => ⟨v.earlier R z a b hb h.1,hd R z _ _ h.2 k.2⟩)

variable {β : Type} [Fintype β] (G : Cell → RingTape → β → Space)

omit [Nonempty ρ] in
theorem second_step (hg : Supplies v b G)
    (hq : ∀ R z z' x x' y, (∀ j < b, v.get R z j = v.get R z' j) →
      Q R z x x' y → Q R z' x x' y)
    (R : RingTape) (x x' : Space) :
    (𝔼 z, flag (v.ok R z b ∧ Q R z x x' (v.get R z b))) ≤
      ∑ i, 𝔼 z, 𝔼 y, flag (Q R z x x' (G i R y)) := by
  refine (hg.2 R (fun z y => Q R z x x' y) (fun z z' y => hq R z z' x x' y)).trans ?_
  exact Finset.sum_le_sum fun _ _ => Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
