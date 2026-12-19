module
public import FormalProof4FHE.TFHE.PBSProgramWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 2048
variable {n d k c a : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def linkedAmount (c G : ℕ) : ℕ :=
  2^35 + 1 + G * (1 + 2^22 + c * 2^29)

theorem linked_bound (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (linkedAmount c os.length:ℝ)/2^79 := by
  have hh := Pivot.joint_bound bits rows t h₀ hd (Tilt.priced hc).1 os h hn
  refine (measureReal_mono fun v hv => Tilt.missed bits t h₀ os v hv).trans (hh.trans ?_)
  rw [linkedAmount]
  push_cast
  rw [mul_add]
  linarith only

def fits (f : Star.TestStep) (n c a : ℕ) (os : List Op) (q : ℕ) : Bool :=
  decide (os.length ≤ 4933 ∧ linkedAmount c os.length ≤ q ∧ Fiber.linked os) ||
  Star.check f n c a (Cone.distinct n os) q

theorem fits_bound (f : Star.TestStep) (hf : Star.valid n f)
    (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (q : ℕ) (h : fits f n c a os q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (q:ℝ)/2^79 := by
  rcases Bool.or_eq_true_iff.mp h with hl|hs
  · obtain ⟨hn,hq,hu⟩ := of_decide_eq_true hl
    exact (linked_bound bits rows t h₀ hd hc os hu hn).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) (by norm_num))
  exact Star.compact f bits rows t hf h₀ hd hc os q hs

/-- The denominator is 2^79. The certificate encodes all costs as
integer upper bounds and checks the rational exponential estimate. -/
def checkWith (f : Star.TestStep) (n d k c a : ℕ) (g : List Op) (q : ℕ) : Bool :=
  decide (valid (n+1) g ∧ 55 ≤ d ∧ d ≤ 256) && Tilt.check d k c a &&
    fits f n c a (program (n+1) g) q

theorem check_bound (f : Star.TestStep) (hf : Star.valid n f)
    (g : List Op) (q : ℕ) (h : checkWith f n d k c a g q) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t d g)) ≤ (q:ℝ)/2^79 := by
  rw [checkWith,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨hv,h₀,hd⟩ := of_decide_eq_true h.1.1
  refine (measureReal_mono ?_).trans (fits_bound bits rows t f hf h₀ hd h.1.2 _ _ h.2)
  exact fun v h => (equivalent bits t g hv v).mp h
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
