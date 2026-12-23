module
public import FormalProof4FHE.TFHE.PBSSeamOutput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
open Fiber
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
    (os : List Op) (p : Op) (w : Sample)

def base (w : Sample) :=
  Response.lowPhase (withRing s w.1) (keyErrors w.2.2) (request s t input w os p) 0

theorem start :
    cell (path s t w (request s t input w os p)) =
    (Scalar.sample s (base s t input os p w) (seen s t input os p w)).1 := by
  have he := Scalar.address (withRing s w.1) (keyErrors w.2.2)
    (request s t input w os p) w.2.1
  change (Response.read (addr (withRing s w.1) (keyErrors w.2.2)
    (request s t input w os p) w.2.1)).1 = _
  rw [he]
  unfold base Fiber.seen
  rfl

theorem shifted (u : Vector) (h : pivot s t input w os p) :
    wires s t input (p::os) (turn s t input os p w u) 0 =
      Layer.output s t w.2.2 (seen s t input os p w + u)
        (Scalar.sample s (base s t input os p w) (seen s t input os p w + u)).1 w.1 := by
  have hc := congrArg Record.current (plan_fixed s t input w os p u)
  change request s t input (turn s t input os p w u) os p = request s t input w os p at hc
  have hp : base s t input os p (turn s t input os p w u) = base s t input os p w := by
    rw [base,hc]
    rfl
  have hm := seen_move s t input os p w u h
  apply CellShift.response
  · rw [start,hp,hm]
  intro i
  rw [hm]
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
