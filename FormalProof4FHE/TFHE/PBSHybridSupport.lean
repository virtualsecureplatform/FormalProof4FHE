module
public import FormalProof4FHE.TFHE.PBSHybridTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers)

/-- Actual primary wires and the verified radii on previously
retained NAND outputs. No condition on a distribution of these wires. -/
def valid (os : List Op) (g : Registers) :=
  (∀ i < os.length, right d k (logic v os) g i) ∧
    ∀ i, os.length ≤ i → g i = f (i-os.length)

theorem extend (os : List Op) (o : Op) (g : Registers) (W : SwitchMasks)
    (h : valid d k v f os g) (ha : keep t d k (logic v os) g o W) :
    valid d k v f (o::os) (step t k g o W) := by
  constructor
  · rintro (_|i) hi
    · exact ha.2
    · exact h.1 i (by simpa using hi)
  · rintro (_|i) hi
    · simp at hi
    · simpa only [step,next,push,List.length_cons,Nat.succ_sub_succ_eq_sub] using
        h.2 i (by simpa using hi)

theorem support (os : List Op) {p q : Registers → ℝ}
    (h : ∀ g, valid d k v f os g → p g ≤ q g) :
    weight t d k v f os p ≤ weight t d k v f os q := by
  induction os generalizing p q with
  | nil => exact h f (by simp [valid])
  | cons o os ih =>
    rw [weight,weight]
    refine ih fun g hg => Finset.expect_le_expect fun W _ => ?_
    by_cases hk : keep t d k (logic v os) g o W
    · exact mul_le_mul_of_nonneg_left (h _ (extend t d k v f os o g W hg hk)) (flag_nonneg _)
    simp only [flag_false hk,zero_mul,le_refl]

theorem pay_nonneg (os : List Op) (o : Op) (tail : List Op) :
    0 ≤ costAt t d k v f os o tail := by
  unfold costAt
  exact nonneg _ _ _ _ _ _ fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
