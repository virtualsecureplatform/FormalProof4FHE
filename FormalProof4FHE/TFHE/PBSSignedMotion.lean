module
public import FormalProof4FHE.TFHE.PBSSignedTarget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (os : List Op) (p : Op)

def mobile (w : Sample) := Stride.Shiftable (plan s t input w os p)

def nudge (w : Sample) (u : Vector) := moved w (Stride.direction (plan s t input w os p)) u

theorem stable (w : Sample) (u : Vector) :
    plan s t input (nudge s t input os p w u) os p = plan s t input w os p := by
  let d := Stride.direction (plan s t input w os p)
  have h : nullOn (prior s t input w os) d := (Stride.direction_exists (plan s t input w os p)).choose_spec.1
  change plan s t input (moved w d u) os p = plan s t input w os p
  rw [plan,plan,prior_fixed s t input w os d u h,request,request,
    wires_fixed s t input w os d u h,wires_fixed s t input w os d u h]

def shiftTable (R : RingTape) (r : RowWords) (u : Vector) (W : SwitchMasks) :=
  (nudge s t input os p (R,W,r) u).2.1

def shiftPerm (R : RingTape) (r : RowWords) (u : Vector) : Equiv.Perm SwitchMasks :=
  Equiv.ofBijective (shiftTable s t input os p R r u) (Finite.injective_iff_bijective.mp (by
    intro W V h
    have he := (stable s t input os p (R,W,r) u).symm.trans
      ((congrArg (fun A => plan s t input (R,A,r) os p) h).trans
        (stable s t input os p (R,V,r) u))
    change W + Direct.move (Stride.direction (plan s t input (R,W,r) os p)) u =
      V + Direct.move (Stride.direction (plan s t input (R,V,r) os p)) u at h
    rw [he] at h
    exact add_right_cancel h))

theorem observe (w : Sample) (u : Vector) (h : mobile s t input os p w) :
    seen s t input os p (nudge s t input os p w u) = seen s t input os p w + fun i => 4*u i := by
  have hc := congrArg Record.current (stable s t input os p w u)
  change request s t input (nudge s t input os p w u) os p = request s t input w os p at hc
  rw [Fiber.seen,hc]
  funext i
  let q := plan s t input w os p
  have he := Direct.delta (withRing s w.1) (keyErrors w.2.2) (request s t input w os p)
    w.2.1 (Stride.direction q) u (some i)
  have ht : coeff (request s t input w os p) (Stride.direction q) = 4 :=
    (Stride.direction_exists q).choose_spec.2 h
  rw [ht] at he
  exact he

def blocked (o : Op) (w : Sample) :=
  mobile s t input os p w ∧ ¬ mobile s t input (p::os) o w

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
