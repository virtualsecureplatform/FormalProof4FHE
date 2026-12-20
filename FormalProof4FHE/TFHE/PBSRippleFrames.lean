module
public import FormalProof4FHE.TFHE.PBSRippleRisk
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

theorem parameters : admissible 1 4800 v := by decide +kernel

def tally (g : ℕ) (a : Key) (z : Frame) :=
  height (prior (secret a.1) t (seed t z a.1 a.2.1 a.2.2.2) a.2 (chain g))

def short (k g : ℕ) (a : Key) (z : Frame) :=
  clear t z g a ∧ tally t g a z < k

def late (k g : ℕ) (a : Key) (z : Frame) :=
  stops k (secret a.1) t (seed t z a.1 a.2.1 a.2.2.2) (chain g) o a.2

def problem (k g : ℕ) (a : Key) (z : Frame) :=
  stopped t g a z ∨ short t k g a z

include hk

theorem low_count (g : ℕ) (hg : 4800 ≤ g) :
    Backward.mass μ (short t k g) ≤ Cascade.reserve (k-1) v := by
  rw [from_keys]
  refine Parallel.from_rows rows _ (reserve_nn _ _ (by norm_num))
    (fun q r => Finset.expect_le Finset.univ_nonempty (fun z _ => ?_))
  have hp := probability 1 (k-1) (secret q) t (fun R => seed t z q R r) r parameters
    (by omega) (chain g) (by simpa [chain] using hg) (Cascade.single _ (self_linked _))
  refine le_trans ?_ hp
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun W _ => monoFlag ?_
  intro h
  exact ⟨h.1,Nat.le_sub_one_of_lt h.2⟩

theorem late_count (g : ℕ) (hg : 4800 ≤ g) :
    Backward.mass μ (late t k g) ≤ Cascade.cost k v g := by
  rw [from_keys]
  refine Parallel.from_rows rows _ (cost_nn _ _ _)
    (fun q r => Finset.expect_le Finset.univ_nonempty (fun z _ => ?_))
  cases g with
  | zero => omega
  | succ n =>
    have hh := applied 1 k (secret q) t (fun R => seed t z q R r) r v (chain n) o o
      parameters hk (by simpa [chain] using hg)
      (Cascade.single _ (self_linked (n+1))) (Or.inl rfl)
    rw [show (chain n).length = n by simp [chain]] at hh
    exact hh
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
