module
public import FormalProof4FHE.TFHE.PBSFiberTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p : Op)

def turn (w : Sample) (u : Vector) := moved w (direction (plan s t input w os p)) u

def changeTable (R : RingTape) (r : RowWords) (u : Vector) (W : SwitchMasks) :=
  (turn s t input os p (R,W,r) u).2.1

def tablePerm (R : RingTape) (r : RowWords) (u : Vector) : Equiv.Perm SwitchMasks :=
  Equiv.ofBijective (changeTable s t input os p R r u) (Finite.injective_iff_bijective.mp (by
    intro W V h
    have he := (plan_fixed s t input (R,W,r) os p u).symm.trans
      ((congrArg (fun A => plan s t input (R,A,r) os p) h).trans
        (plan_fixed s t input (R,V,r) os p u))
    change W + Direct.move (direction (plan s t input (R,W,r) os p)) u =
      V + Direct.move (direction (plan s t input (R,V,r) os p)) u at h
    rw [he] at h
    exact add_right_cancel h))

def seen (w : Sample) :=
  mask (withRing s w.1) (keyErrors w.2.2) (request s t input w os p) w.2.1

theorem seen_move (w : Sample) (u : Vector) (h : pivot s t input w os p) :
    seen s t input os p (turn s t input os p w u) = seen s t input os p w + u := by
  have hc := congrArg Record.current (plan_fixed s t input w os p u)
  change request s t input (turn s t input os p w u) os p = request s t input w os p at hc
  rw [seen,hc]
  exact mask_move _ _ _ _ _ _ ((direction_exists (plan s t input w os p)).choose_spec.2 h)

theorem projected (w : Sample) : ∃ j, wires s t input (p::os) w 0 =
    Layer.output s t w.2.2 (seen s t input os p w) j w.1 := by
  obtain ⟨j,hj⟩ := reproduce s t w.1 w.2.2 (tree input os p.1) (tree input os p.2) w.2.1
  rw [observed,query_eq s t input w os p] at hj
  refine ⟨j,?_⟩
  rw [eval_tree]
  exact hj

def readsLast (o : Op) := o.1 = 0 ∨ o.2 = 0

theorem newest (o : Op) (h : readsLast o) (w : Sample) :
    request s t input w (p::os) o =
      History.combine (decide (o.1 + o.2 = 0)) (wires s t input (p::os) w 0)
        (wires s t input os w (o.1+o.2-1)) := by
  obtain ⟨i,j⟩ := o
  change i = 0 ∨ j = 0 at h
  rcases h with rfl|rfl
  · cases j with
    | zero => rfl
    | succ j =>
      simp only [Nat.zero_add]
      rfl
  cases i with
  | zero => rfl
  | succ i =>
    rw [request,swap_query]
    rfl

/-- Loss of a pivot immediately after a movable query. -/
def lost (o : Op) (w : Sample) :=
  pivot s t input w os p ∧ ¬ pivot s t input w (p::os) o

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
