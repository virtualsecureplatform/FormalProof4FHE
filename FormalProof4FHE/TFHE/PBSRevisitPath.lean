module
public import FormalProof4FHE.TFHE.PBSReserveObstruction
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (t : Twiddles) (z : Frame) (k : Secret) (R : RingTape) (r : RowWords)

/-- Replay the counted starting frame on the actual ring table and row
errors. The switch masks are absent from this expression. -/
def seed (_ : ℕ) := Merge.result t (k,R,0,r) z

theorem seed_blend (q : RowWords) : seed t z k R (blend r q) = seed t z k R r := by
  funext _
  exact candidate_blend (secret k) t R r q (.gate (.leaf 0) (.leaf 0))
    (Merge.representative z.2) z.1

def root (n : ℕ) := tree (seed t z k R r) (chain n) 0

theorem root_step (n : ℕ) : root t z k R r (n+1) = .gate (root t z k R r n)
    (root t z k R r n) := by
  rw [root,chain_step,tree]
  rfl

def stage (a : Key) : ℕ → Frame
  | 0 => z
  | n+1 => advanceState t a (stage a n)

variable (a : Key)

theorem last (n : ℕ) :
    wires (secret a.1) t (seed t z a.1 a.2.1 a.2.2.2) (chain n) a.2 0 = Merge.result t a (stage t z a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain_step,response_eq,Merge.reconstruct,request]
    simp only [ih]
    rfl

theorem replay (n : ℕ) :
    run (withRing (secret a.1) a.2.1) t a.2.2.2 a.2.2.1
      (root t z a.1 a.2.1 a.2.2.2 n) = Merge.result t a (stage t z a n) :=
  (eval_tree (secret a.1) t (seed t z a.1 a.2.1 a.2.2.2) (chain n) a.2 0).symm.trans (last t z a n)

def clear (n : ℕ) (a : Key) :=
  Signed.clear t (secret a.1) (seed t z a.1 a.2.1 a.2.2.2) a.2 (chain n)

theorem entry (h : ¬Merge.silent t z a) : clear t z 1 a :=
  ⟨Stride.of_free _ (Triple.available _ (not_not.mp h)),trivial⟩
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
