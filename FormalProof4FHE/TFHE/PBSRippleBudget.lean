module
public import FormalProof4FHE.TFHE.PBSRippleTrack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
open Merge (Key Frame)
open Backward (danger from_keys)
open Revisit (seed clear stopped)
variable (rows : RowLaws stock) (t : Twiddles) {k : ℕ} (hk : k ≤ 2662)
local notation "μ" => Merge.keys rows
local notation "v" => (101/100:ℚ)
local notation "o" => ((0,0) : Op)
set_option exponentiation.threshold 8192

variable {d g m : ℕ}

include hk in
theorem bound (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ m) :
    Backward.mass μ (danger t d g) ≤ allowance k m +
      (1/2^124 + (1/2^896 + m*(1/2^105))) := by
  refine (Revisit.add rows (fun a z => Revisit.classify t z a hd hu g)).trans
    (add_le_add ((lost rows t hk g).trans (add_le_add le_rfl (growth _ _ hg))) ?_)
  refine (Revisit.add rows (fun _ _ => id)).trans (add_le_add (Revisit.initial_le rows t) ?_)
  refine (Revisit.add rows (fun _ _ => id)).trans (add_le_add (Revisit.heavy_mass rows) ?_)
  exact (Revisit.excess_le rows t g).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hg) (by positivity))

def fixed (k m : ℕ) : ℚ :=
  1/2^2075 + 63/1000 * (209/28 * (2^40 * (181/209)^(5516-4799))) +
  Cascade.small (k-1) v + (1/2^124 + (1/2^896 + m*(1/2^105)))

def fits (k m : ℕ) (p : ℚ) :=
  let x := p - fixed k m
  decide (k ≤ 2662 ∧ 0 ≤ x ∧ squarePrice k m v ≤ x^2)

theorem fixed_cast :
    (fixed k m:ℝ) = Revisit.cost 4800 + Cascade.reserve (k-1) v +
    (1/2^124 + (1/2^896 + m*(1/2^105))) := by
  unfold fixed Revisit.cost AngleCount.discount Leaf.balance Parity.charge Folded.price
  push_cast
  rw [Cascade.small_cast]

theorem certificate (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ m) {p : ℚ}
    (hp : fits k m p) :
    Backward.mass μ (danger t d g) ≤ (p:ℝ) := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hp
  refine (bound rows t ha hd hu hg).trans ?_
  have hw := Rat.cast_le (K := ℝ) |>.mpr hc
  rw [Cascade.square_cast _ _ (by norm_num),Rat.cast_pow] at hw
  have he := le_of_sq_le_sq hw (Rat.cast_nonneg.mpr hb)
  rw [Rat.cast_sub,fixed_cast] at he
  rw [allowance,add_right_comm _ (geometric _ _ _)]
  exact le_sub_iff_add_le'.mp he
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
