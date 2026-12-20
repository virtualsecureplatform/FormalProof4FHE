module
public import FormalProof4FHE.TFHE.PBSPriorityMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Signed (nudge shiftPerm mobile marksAt onList)
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords) (R : RingTape)
variable {b : ℝ} {P : List Cipher → Cipher → Prop} (hp : Covered b P)

def ready : List Cipher → Prop
  | [] => False
  | x::cs => Stride.Shiftable ⟨cs,x⟩

def fires (Q : List Cipher → Cipher → Prop) (w : Sample) :=
  ready (prior s t input w (p::os)) ∧
  Q (prior s t input w (p::os)) (request s t input w (p::os) o)

def selection (W : SwitchMasks) (U : RingTape) :=
  (hp (prior s t input (U,W,r) (p::os))).choose

def selected (W : SwitchMasks) :=
  onList s t r (decide (o.1+o.2 = 0)) (Fiber.side s t input os o r W)
    (selection s t input os p r hp W)

theorem frozen (w : Sample) (u : Vector) :
    prior s t input (nudge s t input os p w u) (p::os) = prior s t input w (p::os) :=
  prior_cons_fixed s t input w os p _ u (Stride.direction_exists (plan s t input w os p)).choose_spec.1

include hp in
theorem nudged (h : readsLast o) (W : SwitchMasks) (u : Vector)
    (hl : fires s t input os p o P (nudge s t input os p (R,W,r) u)) :
    selected s t input os p o r hp W R (seen s t input os p (R,W,r) + fun i => 4*u i) := by
  let w : Sample := (R,W,r)
  let d := Stride.direction (plan s t input w os p)
  let y := nudge s t input os p w u
  have hd : nullOn (prior s t input w os) d := (Stride.direction_exists (plan s t input w os p)).choose_spec.1
  have hm : mobile s t input os p w := by
    have ht : ready (prior s t input y (p::os)) := hl.1
    rw [show y = nudge s t input os p w u from rfl,frozen] at ht
    exact ht
  obtain ⟨i,hi⟩ := (hp (prior s t input y (p::os))).choose_spec
    (request s t input y (p::os) o) hl.2
  obtain ⟨j,hj⟩ := Fiber.projected s t input os p y
  have hv : seen s t input os p y = seen s t input os p w + fun i => 4*u i :=
    Signed.observe s t input os p w u hm
  have hw : prior s t input y (p::os) = prior s t input w (p::os) :=
    frozen s t input os p w u
  have hs : wires s t input os y (o.1+o.2-1) = Fiber.side s t input os o r W R :=
    wires_fixed s t input w os d u hd _
  rw [newest s t input os p o h,hj,hv,hs,hw] at hi
  exact ⟨j,i,hi⟩

theorem remains (W : SwitchMasks) (u v : Vector)
    (h : Stride.Same u v) :
    selected s t input os p o r hp W R u = selected s t input os p o r hp W R v := by
  have ht (k : Fin 2048) : (refTrial s t r u k).state R stock.n =
      (refTrial s t r v k).state R stock.n := (Stride.trace_same s t r R k h).1
  simp only [selected,onList,marksAt,ht]
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
