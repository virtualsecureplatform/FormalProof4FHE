module
public import FormalProof4FHE.TFHE.PBSFiberObserve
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
  (os : List Op) (p o : Op) (r : RowWords)

def guesses (W : SwitchMasks) (R : RingTape) :=
  targets (prior s t input (R,W,r) (p::os))

def side (W : SwitchMasks) (R : RingTape) :=
  wires s t input os (R,W,r) (o.1+o.2-1)

def hitList (W : SwitchMasks) :=
  inList s t r (decide (o.1+o.2 = 0)) (side s t input os o r W)
    (guesses s t input os p r W)

theorem turn_lost (h : readsLast o) (hn : os.length+1 ≤ 846)
    (R : RingTape) (W : SwitchMasks) (u : Vector)
    (hl : lost s t input os p o (turn s t input os p (R,W,r) u)) :
    hitList s t input os p o r W R (seen s t input os p (R,W,r) + u) := by
  let w : Sample := (R,W,r)
  let d := direction (plan s t input w os p)
  let y := turn s t input os p w u
  have hd : nullOn (prior s t input w os) d := (direction_exists (plan s t input w os p)).choose_spec.1
  have hp : pivot s t input w os p := by
    have ht : Free (plan s t input (moved w d u) os p) := hl.1
    rw [plan_fixed] at ht
    exact ht
  have hc : (prior s t input y (p::os)).length ≤ 846 := by
    rw [prior_length,List.length_cons]
    exact hn
  obtain ⟨i,hi⟩ := caught _ hc (request s t input y (p::os) o) hl.2
  obtain ⟨j,hj⟩ := projected s t input os p y
  have hv : seen s t input os p y = seen s t input os p w + u :=
    seen_move s t input os p w u hp
  have hw : prior s t input y (p::os) = prior s t input w (p::os) :=
    prior_cons_fixed s t input w os p d u hd
  have hs : wires s t input os y (o.1+o.2-1) = side s t input os o r W R :=
    wires_fixed s t input w os d u hd _
  rw [newest s t input os p o h,hj,hv,hs,hw] at hi
  exact ⟨j,i,hi⟩

theorem loss_by_table (h : readsLast o) (hn : os.length+1 ≤ 846) (R : RingTape) :
    (𝔼 W, flag (lost s t input os p o (R,W,r))) ≤
      𝔼 W, 𝔼 v, flag (hitList s t input os p o r W R v) := by
  rw [average_shift (tablePerm s t input os p R r)]
  apply Finset.expect_le_expect
  intro W _
  let F := fun v => flag (hitList s t input os p o r W R v)
  let E := Equiv.addLeft (seen s t input os p (R,W,r))
  refine le_trans ?_ (Fintype.expect_equiv E (fun u => F (E u)) F (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  exact monoFlag (turn_lost s t input os p o r h hn R W u)

/-- Only the preceding pivot is required. All earlier rows may be
linearly dependent and their observed errors may be correlated. -/
theorem loss_average (h : readsLast o) (hn : os.length+1 ≤ 846) :
    (𝔼 R, 𝔼 W, flag (lost s t input os p o (R,W,r))) ≤ 1/2^50 := by
  refine le_trans (Finset.expect_le_expect fun R _ =>
    loss_by_table s t input os p o r h hn R) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  exact list_bound s t r _ (side s t input os o r W) (guesses s t input os p r W)
    card_labels.le

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
