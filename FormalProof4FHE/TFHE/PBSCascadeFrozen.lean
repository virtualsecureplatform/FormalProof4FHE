module
public import FormalProof4FHE.TFHE.PBSCascadeAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

variable (os : List Op) (p o : Op)
local notation "N" => (p::os)
local notation "M" => (os.length+1)
local notation "Wgt" => factor k s t input N
local notation "T" => Priority.rate s t r (Priority.reuse o) (spanSize k M)
open Signed (mobile nudge shiftPerm)

/-- All previous shifts are available and this one is the first to
fail, after reaching at least k successful binary eliminations. -/
def stops (w : Sample) := Signed.clear t s input w os ∧
  k ≤ height (prior s t input w os) ∧ ¬mobile s t input os o w

theorem preserved {w v : Sample} (he : prior s t input w os = prior s t input v os)
    (hc : Signed.clear t s input w os) : Signed.clear t s input v os := by
  induction os with
  | nil => trivial
  | cons b l ih =>
    rw [prior,prior,List.cons.injEq] at he
    refine ⟨?_,ih he.2 hc.2⟩
    change Stride.Shiftable ⟨prior s t input v l,request s t input v l b⟩
    rw [←he.1,←he.2]
    exact hc.1

theorem advance_bound (W : SwitchMasks) (u : Vector)
    (hs : stops k s t input N o (nudge s t input os p (R,W,r) u)) :
    Signed.clear t s input (R,W,r) N ∧ k ≤ height (prior s t input (R,W,r) N) :=
  ⟨preserved s t input N (Priority.frozen _ _ _ _ _ _ _) hs.1,
    by simpa only [Priority.frozen] using hs.2.1⟩

theorem covers (w : Sample) (hs : stops k s t input N o w)
    {j : ℕ} (hj : j ≤ height (prior s t input w N)) :
    fires s t input os p o (Priority.blocked j M) w :=
  ⟨hs.1.1,hj,(prior_length s t input w N).le,hs.2.2⟩

theorem rescale (b : Bool) (x y : ℝ) (hx : 0 ≤ x) :
    Priority.rate s t r b (x*y) R = Real.sqrt x * Priority.rate s t r b y R := by
  unfold Priority.rate Priority.energy
  rw [← Real.sqrt_mul hx]
  apply congrArg Real.sqrt
  rw [mul_left_comm x]
  apply congrArg ((2048:ℝ) * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
