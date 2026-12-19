module
public import FormalProof4FHE.TFHE.PBSParityTarget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Signed (marksAt onList)
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords)

def labels (W : SwitchMasks) (R : RingTape) :=
  menu (os.length+1) (prior s t input (R,W,r) (p::os))

def matching (W : SwitchMasks) :=
  onList s t r (decide (o.1+o.2 = 0)) (Fiber.side s t input os o r W)
    (labels s t input os p r W)

theorem moved_match (h : readsLast o)
    (R : RingTape) (W : SwitchMasks) (u : Vector)
    (hl : lost s t input os p o (turn s t input os p (R,W,r) u)) :
    matching s t input os p o r W R (seen s t input os p (R,W,r) + u) := by
  let w : Sample := (R,W,r)
  let d := direction (plan s t input w os p)
  let y := turn s t input os p w u
  have hd : nullOn (prior s t input w os) d := (direction_exists (plan s t input w os p)).choose_spec.1
  have hp : pivot s t input w os p := by
    have ht : Free (plan s t input (moved w d u) os p) := hl.1
    rw [plan_fixed] at ht
    exact ht
  have hc : (prior s t input y (p::os)).length ≤ os.length+1 := by
    rw [prior_length,List.length_cons]
  obtain ⟨i,hi⟩ := listed _ _ hc (request s t input y (p::os) o) hl.2
  obtain ⟨j,hj⟩ := Fiber.projected s t input os p y
  have hv : seen s t input os p y = seen s t input os p w + u :=
    seen_move s t input os p w u hp
  have hw : prior s t input y (p::os) = prior s t input w (p::os) :=
    prior_cons_fixed s t input w os p d u hd
  have hs : wires s t input os y (o.1+o.2-1) = Fiber.side s t input os o r W R :=
    wires_fixed s t input w os d u hd _
  rw [newest s t input os p o h,hj,hv,hs,hw] at hi
  exact ⟨j,i,hi⟩

theorem pointwise (h : readsLast o) (R : RingTape) :
    (𝔼 W, flag (lost s t input os p o (R,W,r))) ≤
      𝔼 W, 𝔼 v, flag (matching s t input os p o r W R v) := by
  rw [average_shift (tablePerm s t input os p R r)]
  apply Finset.expect_le_expect
  intro W _
  let F := fun v => flag (matching s t input os p o r W R v)
  let E := Equiv.addLeft (seen s t input os p (R,W,r))
  refine le_trans ?_ (Fintype.expect_equiv E (fun u => F (E u)) F (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  exact monoFlag (moved_match s t input os p o r h R W u)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
