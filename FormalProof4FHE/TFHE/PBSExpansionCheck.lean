module
public import FormalProof4FHE.TFHE.PBSExpansionPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

variable (rows : RowLaws stock)
variable {p q k g m e : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun ps => Set.ofPred (Tilt.failure bits w d ps)
local notation "G" => List.toFinset (Chronology.graph n os)

def costBound (k g e p : ℕ) : ℚ :=
  1/2^p + (k*(1/2^e) + 209/28*(2^40*(181/209)^(5516-(g-1))))

theorem check {u : ℕ} (H : Hybrid.Budget d p q) (hc : FanIn.fits k e m)
    (hn : covers n k g os) (hg : g ≤ 5517) (h : costBound k g e p ≤ 1/2^u) :
    (P).real (F os) ≤ os.length * (1/2^u) := by
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  unfold costBound at hr
  push_cast at hr
  exact (bound_failure bits w d os rows H hc hn hg).trans
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

theorem enough (t : Term n) (hk : (nodes t).length < 2*k)
    (hg : (pool t).card ≤ g) : compact k g t := by
  have h := small t
  have hx := capacity t
  exact ⟨by omega,hg⟩

theorem shallow (n : ℕ) (hh : ∀ i, Layer.depth os i ≤ 11)
    (hk : 1024 ≤ k) (hg : 2047 ≤ g) : covers n k g os := by
  intro i _
  let v := expr n os i
  have h₁ := size v
  have h₂ : depth v ≤ 11 := (shape n os i).2.trans_le (hh i)
  have h₃ := h₁.trans (Nat.pow_le_pow_right (by decide) h₂)
  have h₄ := capacity v
  change compact k g v
  norm_num at h₃
  exact enough v (by omega) (by omega)

theorem unfolded (n : ℕ) (hn : ∀ i < os.length, (nodes (expr n os i)).length < 2*k)
    (hk : 2*k ≤ g+1) : covers n k g os := by
  intro i hi
  have hl := hn i hi
  have hc := capacity (expr n os i)
  exact enough _ hl (by omega)
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
