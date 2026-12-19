module
public import FormalProof4FHE.TFHE.PBSVerifiedBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verified
open Double Triple.Dormant Fiber Slide

open Circuit.Radius (missed base)
open Branch (atGate measured gap novel split_gate priced)
set_option exponentiation.threshold 8192
variable {n d k c a : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem outputs (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (f : Route.Score) (hf : priced n d f) (limit : ℕ) (hl : limit ≤ 959)
    (os : List Op) (h : Route.accepts f limit os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Tilt.missed bits t h₀ os v hv).trans
    (used bits rows t f h₀ hd hc hf limit hl os h)

theorem share (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (f : Route.Score) (hf : priced n d f) (limit : ℕ) (hl : limit ≤ 959)
    (os : List Op) (h : Route.accepts f limit (Cone.distinct n os)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  (measureReal_mono fun v hv => Tilt.compact bits t h₀ os v hv).trans
    (outputs bits rows t h₀ hd hc f hf limit hl _ h)

def check (n c a : ℕ) (os : List Op) (q : ℕ) := decide
  (Route.accepts (Pivot.score n c a) 4095 os ∧ amount (Pivot.score n c a) os ≤ q)

/-- An integer certificate for the joint failure probability of all
reads and writes of the program, under the one shared key law. -/
theorem verify (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (q : ℕ) (h : check n c a os q) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤ (q:ℝ)/2^79 := by
  obtain ⟨hh,hm⟩ := of_decide_eq_true h
  refine (sum_bound bits rows t _ h₀ hd hc (Pivot.scored hc) 4095 (by decide) os hh).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num)

theorem compact (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (q : ℕ) (h : check n c a (Cone.distinct n os) q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (q:ℝ)/2^79 :=
  (measureReal_mono fun v hv =>
    Tilt.missed bits t h₀ _ v (Tilt.compact bits t h₀ os v hv)).trans
      (verify bits rows t h₀ hd hc _ _ h)

theorem single (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (os : List Op) (h : check n c a (Cone.distinct n os) (2^39)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ 1/2^40 :=
  (compact bits rows t h₀ hd hc os _ h).trans (by norm_num)
end Circuit.Verified
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
