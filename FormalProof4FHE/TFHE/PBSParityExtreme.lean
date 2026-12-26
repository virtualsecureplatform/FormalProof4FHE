module
public import FormalProof4FHE.TFHE.PBSParityExposure
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)

theorem pick {X : Type} [Fintype X] [Nonempty X]
    (a : X → Prop) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ x, (𝔼 y, flag (a y) * p y) ≤ p x := by
  obtain ⟨x,_,h⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨x,Finset.expect_le Finset.univ_nonempty fun y hy => ?_⟩
  exact (mul_le_of_le_one_left (hp y) ((monoFlag (b := True) fun _ => trivial).trans_eq
    (flag_true trivial))).trans (h y hy)

theorem extreme (os : List Op) (p : Registers → ℝ) (hp : ∀ g, 0 ≤ p g) :
    ∃ g, Hybrid.weight t d k v f os p ≤ p g := by
  induction os generalizing p with
  | nil => exact ⟨f,le_rfl⟩
  | cons o os ih =>
    rw [Hybrid.weight]
    obtain ⟨g,hg⟩ := ih (fun g => Hybrid.advance t d k (logic v os) g o p)
      (fun _ => Finset.expect_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (hp _))
    obtain ⟨W,hw⟩ := pick (Hybrid.keep t d k (logic v os) g o)
      (fun W => p (Hybrid.step t k g o W)) (fun W => hp _)
    exact ⟨Hybrid.step t k g o W,hg.trans hw⟩

theorem maximize (os : List Op) (o : Op) (tail : List Op) :
    ∃ g, Hybrid.correctionAt t d k v f os o tail ≤
      𝔼 W, flag (disrupted (secret k.1) t (k.2.1,W,k.2.2) g o tail) := by
  obtain ⟨g,hg⟩ := extreme t d k v f os
    (fun g => 𝔼 W, flag (disrupted (secret k.1) t (k.2.1,W,k.2.2) g o tail))
    (fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
  exact ⟨g,(Hybrid.monotone t d k v f os (fun g => loss t d k (logic v os) g o tail)).trans hg⟩
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
