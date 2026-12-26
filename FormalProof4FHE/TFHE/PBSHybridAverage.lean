module
public import FormalProof4FHE.TFHE.PBSHybridLaw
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
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

theorem mean_le {f g : Base n → ℝ} (h : ∀ x, f x ≤ g x) :
    mean rows f ≤ mean rows g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) measureReal_nonneg

theorem mean_add (f g : Base n → ℝ) :
    mean rows (fun x => f x + g x) = mean rows f + mean rows g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_mul (a : ℝ) (f : Base n → ℝ) :
    mean rows (fun x => a * f x) = a * mean rows f := by
  simp only [mean,Finset.mul_sum,mul_left_comm a]

theorem mean_expect {X : Type} [Fintype X] (f : X → Base n → ℝ) :
    mean rows (fun a => 𝔼 x, f x a) = 𝔼 x, mean rows (f x) := by
  simp only [mean,Finset.expect_sum_comm,←Finset.mul_expect]

def source := Shared.Circuit.source bits

def input (x : Base n) : Registers := Circuit.inputs bits x.1.1 x.2

theorem correct (hd : 42 ≤ d) (os : List Op) (x : Base n) (W : SwitchMasks) :
    Tilt.failure bits t d os (batch x W) ↔
      fails t d x.1 (source bits) (input bits x) os W := by
  simp only [Tilt.failure,Profile.word hd,fails,right]
  rfl

def tailMean (os tail : List Op) :=
  mean rows fun x : Base n => tailRisk t d x.1 (source bits) (input bits x) os tail

theorem experiment (hd : 42 ≤ d) (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) =
      tailMean t d bits rows [] os := by
  rw [probability]
  unfold tailMean
  simp only [correct t d bits hd,tailRisk,weight,risk,logic]
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
