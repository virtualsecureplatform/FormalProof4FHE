module
public import FormalProof4FHE.TFHE.PBSBundleCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Signed (nudge mobile shiftPerm)
open Priority (fires frozen rate)
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords) (R : RingTape) (k : ℕ)

def caught (W : SwitchMasks) (v : Vector) :=
  let j := CellShift.start s t input os p (R,W,r)
  let E := hit s t r (Priority.reuse o) (Fiber.side s t input os o r W R)
    (prior s t input (R,W,r) (p::os)) k R
  E j v ∨ E (j-1) v

theorem nudged (h : readsLast o) (W : SwitchMasks) (u : Vector)
    (hl : fires s t input os p o (Cascade.stall k) (nudge s t input os p (R,W,r) (Stride.coarse u))) :
    caught s t input os p o r R k W (Stride.floor4 (seen s t input os p (R,W,r)) + u) := by
  let w : Sample := (R,W,r)
  let d := Stride.direction (plan s t input w os p)
  let y := nudge s t input os p w (Stride.coarse u)
  have hd : nullOn (prior s t input w os) d := (Stride.direction_exists (plan s t input w os p)).choose_spec.1
  have hm : mobile s t input os p w := by
    have ht : Priority.ready (prior s t input y (p::os)) := hl.1
    rw [show y = nudge s t input os p w (Stride.coarse u) from rfl,frozen] at ht
    exact ht
  have hi := hl.2
  have hj := CellShift.alternatives s t input os p w u hm
  have hw : prior s t input y (p::os) = prior s t input w (p::os) :=
    frozen s t input os p w (Stride.coarse u)
  have hs : wires s t input os y (o.1+o.2-1) = Fiber.side s t input os o r W R :=
    wires_fixed s t input w os d (Stride.coarse u) hd _
  rw [newest s t input os p o h,hs,hw] at hi
  rcases hj with hj|hj
  · change wires s t input (p::os) y 0 = _ at hj
    rw [hj] at hi
    exact Or.inl hi
  change wires s t input (p::os) y 0 = _ at hj
  rw [hj] at hi
  exact Or.inr hi

theorem per_table (h : readsLast o) (W : SwitchMasks) :
    (𝔼 u, flag (fires s t input os p o (Cascade.stall k)
      (nudge s t input os p (R,W,r) (Stride.coarse u)))) ≤ rate s t r (Priority.reuse o) (price k) R := by
  refine le_trans ?_ (local_rate s t r _ (Fiber.side s t input os o r W R)
    (prior s t input (R,W,r) (p::os)) k R (CellShift.start s t input os p (R,W,r)))
  let F := fun v => flag (caught s t input os p o r R k W v)
  let E := Equiv.addLeft (Stride.floor4 (seen s t input os p (R,W,r)))
  refine le_trans ?_ (Fintype.expect_equiv E (fun u => F (E u)) F (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  exact monoFlag (nudged s t input os p o r R k h W u)

/-- The weight is allowed to depend on the entire list of prior
requests. Every term uses the same ring tape and the same row errors. -/
theorem weighted (h : readsLast o)
    (f : List Cipher → ℝ) (hf : ∀ cs, 0 ≤ f cs) :
    (𝔼 W, f (prior s t input (R,W,r) (p::os)) * flag (fires s t input os p o (Cascade.stall k) (R,W,r))) ≤
      (𝔼 W, f (prior s t input (R,W,r) (p::os))) * rate s t r (Priority.reuse o) (price k) R := by
  rw [average_shift (fun u => shiftPerm s t input os p R r (Stride.coarse u)),Finset.expect_mul]
  apply Finset.expect_le_expect
  intro W _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (per_table s t input os p o r R k h W) (hf _))
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro u _
  let w := nudge s t input os p (R,W,r) (Stride.coarse u)
  change f (prior s t input w (p::os)) * flag (fires s t input os p o (Cascade.stall k) w) ≤ _
  unfold w
  rw [frozen]
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
