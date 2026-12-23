module
public import FormalProof4FHE.TFHE.PBSHybridProject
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

/-- A positive linear functional on functions of the registers.
The recursion is a counting rule, not an execution with added coins. -/
def weight : List Op → (Registers → ℝ) → ℝ
  | [], p => p f
  | o::os, p => weight os (fun g => advance t d k (logic v os) g o p)

theorem zero (os : List Op) : weight t d k v f os (fun _ => 0) = 0 := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [weight,advance,mul_zero,Fintype.expect_const,ih]

theorem add (os : List Op) (p q : Registers → ℝ) :
    weight t d k v f os (fun g => p g + q g) =
      weight t d k v f os p + weight t d k v f os q := by
  induction os generalizing p q with
  | nil => rfl
  | cons o os ih =>
    simp only [weight,advance,mul_add,Finset.expect_add_distrib]
    apply ih

theorem scale_step (o : Op) (a : ℝ) (p : Registers → ℝ) :
    advance t d k v f o (fun g => a * p g) = a * advance t d k v f o p := by
  rw [advance,advance,Finset.mul_expect]
  exact Finset.expect_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scale (os : List Op) (a : ℝ) (p : Registers → ℝ) :
    weight t d k v f os (fun g => a * p g) = a * weight t d k v f os p := by
  induction os generalizing p with
  | nil => rfl
  | cons o os ih =>
    rw [weight,weight]
    refine Eq.trans (congrArg (weight t d k v f os) (funext ?_))
      (ih (fun g => advance t d k (logic v os) g o p))
    exact fun g => scale_step t d k (logic v os) g o a p

theorem monotone (os : List Op) {p q : Registers → ℝ} (h : ∀ g, p g ≤ q g) :
    weight t d k v f os p ≤ weight t d k v f os q := by
  induction os generalizing p q with
  | nil => exact h f
  | cons o os ih =>
    rw [weight,weight]
    exact ih fun _ => Finset.expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_left (h _) (flag_nonneg _)

theorem nonneg (os : List Op) {p : Registers → ℝ} (h : ∀ g, 0 ≤ p g) :
    0 ≤ weight t d k v f os p :=
  (zero t d k v f os).symm.le.trans (monotone t d k v f os h)

theorem constant (os : List Op) (a : ℝ) (ha : 0 ≤ a) :
    weight t d k v f os (fun _ => a) ≤ a := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [weight]
    refine (monotone t d k v f os fun _ => ?_).trans ih
    refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
    exact mul_le_of_le_one_left ha ((monoFlag (b := True) fun _ => trivial).trans_eq (flag_true trivial))
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
