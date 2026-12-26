module
public import FormalProof4FHE.TFHE.PBSParityWalkCertificate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]

def unitMass (p : B → ℝ) := ∑ b, (p b)^2 ≤ 1

def mix (v : B → A) (p : B → ℝ) (f : A → ℝ) (z : A) :=
  ∑ b, p b * f (z + v b)

def forces : List (B → A) → (A → ℝ) → ℝ → Prop
  | [], f, D => ∀ z, f z ≤ D
  | v :: vs, f, D => ∀ p, unitMass p → forces vs (mix v p f) D

theorem commute (v w : B → A) (p q : B → ℝ) (f : A → ℝ) :
    mix v p (mix w q f) = mix w q (mix v p f) := by
  ext z
  simp only [mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [add_right_comm z,mul_left_comm]

theorem perm {V W : List (B → A)} (h : V.Perm W) (f : A → ℝ) (D : ℝ)
    (hV : forces V f D) : forces W f D := by
  induction h generalizing f with
  | nil => exact hV
  | cons v _ ih =>
    rw [forces] at hV ⊢
    exact fun p hp => ih _ (hV p hp)
  | swap v w vs =>
    simp only [forces] at hV ⊢
    intro p hp q hq
    rw [commute]
    exact hV q hq p hp
  | trans _ _ ih jk => exact jk _ (ih _ hV)
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
