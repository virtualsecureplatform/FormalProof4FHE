module
public import FormalProof4FHE.TFHE.PBSExposureFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
variable {ρ α β : Type} [Fintype ρ] [Fintype α] [Fintype β]

theorem reorder (f : ρ → α → α → ℝ) :
    (𝔼 z, 𝔼 u, 𝔼 w, f z u w) = 𝔼 u, 𝔼 w, 𝔼 z, f z u w := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ (fun z w => f z x w)

variable (v : Trace ρ) (b : ℕ) (F : RingTape → α → Space)
  (Q : RingTape → ρ → Space → Space → Space → Prop) (G : Cell → RingTape → β → Space)

theorem middle (hg : Supplies v b G)
    (hq : ∀ R z z' x x' y, (∀ j < b, v.get R z j = v.get R z' j) →
      Q R z x x' y → Q R z' x x' y) (R : RingTape) :
    (𝔼 z, 𝔼 u, 𝔼 w, flag (v.ok R z b ∧ Q R z (F R u) (F R w) (v.get R z b))) ≤
      ∑ i, 𝔼 z, 𝔼 u, 𝔼 w, 𝔼 y, flag (Q R z (F R u) (F R w) (G i R y)) := by
  rw [reorder]
  refine le_trans (Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun w _ =>
    second_step v b Q G hg hq R (F R u) (F R w)) ?_
  simp only [Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun _ _ => (reorder _).symm.le

variable [Nonempty ρ] [Nonempty α]
set_option exponentiation.threshold 4096

theorem inner (hf : Light F) (hg : Supplies v b G)
    (hq : ∀ R z z' x x' y, (∀ j < b, v.get R z j = v.get R z' j) →
      Q R z x x' y → Q R z' x x' y)
    (hr : ∀ R z x x' y y', Q R z x x' y → Q R z x x' y' → rect x x' y y') :
    (𝔼 R, 𝔼 z, 𝔼 u, 𝔼 w, flag (v.ok R z b ∧ Q R z (F R u) (F R w) (v.get R z b))) ≤
      1/2^1296 := by
  refine (Finset.expect_le_expect fun R _ => middle v b F Q G hg hq R).trans ?_
  rw [Finset.expect_sum_comm]
  have he (i) : (𝔼 R, 𝔼 z, 𝔼 u, 𝔼 w, 𝔼 y,
      flag (Q R z (F R u) (F R w) (G i R y))) ≤ 1/2^1307 :=
    Rectangle.second F (G i) hf (hg.1 i) (fun R z u w y => Q R z (F R u) (F R w) (G i R y))
      (fun R z _ _ _ _ => hr R z _ _ _ _)
  refine (Finset.sum_le_sum fun i _ => he i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
