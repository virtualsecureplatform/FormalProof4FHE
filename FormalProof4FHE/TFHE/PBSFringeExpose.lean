module
public import FormalProof4FHE.TFHE.PBSFringeChoose
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {ρ α β : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Fintype β]
variable (v : Exposure.Trace ρ) (a b c t : ℕ)
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (R : RingTape) (x x' : Space) (s w : Finset Op)

theorem expose (hb : Seam.offers v b G) (hc : Seam.offers v c H) (hl : c < b)
    (P : ρ → Space → Space → Prop)
    (hp : ∀ z z' y w, (∀ j < c, v.get R z j = v.get R z' j) → P z y w → P z' y w)
    {r : ℝ} (h : ∀ z, (∑ i, 𝔼 u, ∑ j, 𝔼 w, flag (P z (G i R u) (H j R w))) ≤ r) :
    (𝔼 z, flag (v.ok R z b ∧ P z (v.get R z b) (v.get R z c))) ≤ (1/8) * ((1/8) * r) := by
  let Q := fun z y => P z y (v.get R z c)
  have hq : ∀ z z' y, (∀ j < b, v.get R z j = v.get R z' j) → Q z y → Q z' y := by
    intro z z' y hh hv
    unfold Q
    rw [←hh _ hl]
    exact hp z z' _ _ (fun j hj => hh j (hj.trans hl)) hv
  refine (hb R Q hq).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hk (i : Cell) : (𝔼 z, 𝔼 u, flag (v.ok R z b ∧ Q z (G i R u))) ≤
      (1/8) * 𝔼 z, 𝔼 u, ∑ j, 𝔼 w, flag (P z (G i R u) (H j R w)) := by
    rw [Finset.expect_comm,Finset.expect_comm (f := fun z u => ∑ j, 𝔼 w, flag (P z (G i R u) (H j R w))),Finset.mul_expect]
    refine Finset.expect_le_expect fun u _ => ?_
    rw [Finset.expect_sum_comm]
    refine le_trans ?_ ((hc R (fun z w => P z (G i R u) w)
      (fun z z' w => hp z z' _ _)).trans ?_)
    · exact Finset.expect_le_expect fun z _ => monoFlag fun h => ⟨v.earlier _ z b c hl h.1,h.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Finset.sum_le_sum fun _ _ => Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => monoFlag And.right
  refine (Finset.sum_le_sum fun i _ => hk i).trans ?_
  rw [← Finset.mul_sum,←Finset.expect_sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.expect_le Finset.univ_nonempty (fun z _ => h z)
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
