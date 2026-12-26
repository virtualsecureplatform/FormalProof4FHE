module
public import FormalProof4FHE.TFHE.PBSInspectTree
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Inspect
open Double Triple.Dormant
/-- Check external gate numbers in one forward pass. -/
def legal : ℕ → List Op → Bool
  | _, [] => true
  | N, o::ps => decide (o.1 < N ∧ o.2 < N) && legal (N+1) ps

theorem append (N : ℕ) (g : List Op) (o : Op) :
    legal N (g ++ [o]) = (legal N g && decide (o.1 < N+g.length ∧ o.2 < N+g.length)) := by
  induction g generalizing N with
  | nil => simp [legal]
  | cons p ps ih =>
    simp only [List.cons_append,legal,ih,Bool.and_assoc,List.length_cons]
    rw [show N+1+ps.length = N+(ps.length+1) by omega]

theorem reverse (N : ℕ) (os : List Op) :
    legal N os.reverse ↔ Program.legal N os := by
  induction os with
  | nil => exact iff_of_true rfl trivial
  | cons o ps ih =>
    rw [List.reverse_cons,append,Bool.and_eq_true,ih,List.length_reverse,
      decide_eq_true_eq,Program.legal,and_comm]

theorem valid (N : ℕ) (g : List Op) :
    legal N g ↔ Program.valid N g := by
  simpa only [List.reverse_reverse,Program.valid] using reverse N g.reverse

/-- Accumulate the same list of relative instructions while carrying
the number of earlier outputs instead of recomputing it at every gate. -/
def lower (N : ℕ) : ℕ → List Op → List Op → List Op
  | _, [], a => a
  | k, o::ps, a => lower N (k+1) ps (Program.relative N k o :: a)

theorem snoc (N k : ℕ) (g : List Op) (o : Op) (a : List Op) :
    lower N k (g ++ [o]) a = Program.relative N (k+g.length) o :: lower N k g a := by
  induction g generalizing k a with
  | nil => simp [lower]
  | cons p ps ih =>
    rw [List.cons_append,lower,ih,List.length_cons,lower]
    rw [show k+1+ps.length = k+(ps.length+1) by omega]

def program (N : ℕ) (g : List Op) := lower N 0 g []

theorem equivalent (N : ℕ) (g : List Op) : program N g = Program.program N g := by
  induction g using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps o ih =>
    unfold program Program.program at *
    rw [snoc,ih,Nat.zero_add,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Program.lower,List.length_reverse]
end Circuit.Inspect
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
