module
public import FormalProof4FHE.TFHE.PBSPivotTarget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Signed (blocked nudge mobile stable observe onList)

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords)

def selection (W : SwitchMasks) (R : RingTape) :=
  menu (prior s t input (R,W,r) (p::os))

def selected (W : SwitchMasks) :=
  onList s t r (decide (o.1+o.2 = 0)) (Fiber.side s t input os o r W)
    (selection s t input os p r W)

theorem nudged (h : readsLast o) (hn : os.length+1 ≤ 4932)
    (R : RingTape) (W : SwitchMasks) (u : Vector)
    (hl : blocked s t input os p o (nudge s t input os p (R,W,r) u)) :
    selected s t input os p o r W R (seen s t input os p (R,W,r) + fun i => 4*u i) := by
  let w : Sample := (R,W,r)
  let d := Stride.direction (plan s t input w os p)
  let y := nudge s t input os p w u
  have hd : nullOn (prior s t input w os) d := (Stride.direction_exists (plan s t input w os p)).choose_spec.1
  have hp : mobile s t input os p w := by
    have ht : Stride.Shiftable (plan s t input (nudge s t input os p w u) os p) := hl.1
    rw [Signed.stable] at ht
    exact ht
  have hc : (prior s t input y (p::os)).length ≤ os.length+1 := by
    rw [prior_length,List.length_cons]
  obtain ⟨i,hi⟩ := listed _ (hc.trans hn) (request s t input y (p::os) o) hl.2
  obtain ⟨j,hj⟩ := Fiber.projected s t input os p y
  have hv : seen s t input os p y = seen s t input os p w + fun i => 4*u i :=
    observe s t input os p w u hp
  have hw : prior s t input y (p::os) = prior s t input w (p::os) :=
    prior_cons_fixed s t input w os p d u hd
  have hs : wires s t input os y (o.1+o.2-1) = Fiber.side s t input os o r W R :=
    wires_fixed s t input w os d u hd _
  rw [newest s t input os p o h,hj,hv,hs,hw] at hi
  exact ⟨j,i,hi⟩


end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
