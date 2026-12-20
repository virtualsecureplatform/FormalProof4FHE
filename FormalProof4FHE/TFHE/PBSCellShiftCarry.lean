module
public import FormalProof4FHE.TFHE.PBSCellShiftRound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Stride (coarse floor4)
variable (s : Setup stock)

theorem cast {x y : ℤ} (h : (x:Z) = (y:Z)) :
    x ≡ y [ZMOD 65536] := by
  have hv := congrArg Fin.val h
  rw [Fin.val_intCast,Fin.val_intCast] at hv
  norm_num [Int.ModEq] at hv ⊢
  omega

theorem congruence (w x : ℤ) (v u : Vector)
    (h : (w:Z) = (x:Z) + 4*changeAt s (coarse u) none) :
    w ≡ bias s x v + (changeAt s (floor4 (floor4 v+u)) none).val [ZMOD 65536] := by
  apply cast
  rw [h,bias,dot]
  push_cast
  abel

theorem choices (a : AddressData stock) (v u : Vector) (x : ℤ)
    (hm : a.mask = lift (v+floor4 u))
    (hb : (a.body:Z) = (x:Z) + 4*changeAt s (coarse u) none) :
    ((-nearest (a.body-a.correction.tdiv 2) 5:ℤ):Index) =
      index s (initial s x v) (floor4 v+u) ∨
    ((-nearest (a.body-a.correction.tdiv 2) 5:ℤ):Index) =
      index s (initial s x v-1) (floor4 v+u) := by
  rw [correction a v u hm]
  exact two _ _ _ _ _ (even _) (congruence s _ _ v u hb)

variable (t : Twiddles) (input : ℕ → Cipher) (os : List Op) (p : Op)
  (w : Sample) (u : Vector)

def start := initial s (path s t w (request s t input w os p)).addr.body (seen s t input os p w)

open Signed (mobile nudge)
theorem body (h : mobile s t input os p w) :
    let y := nudge s t input os p w (coarse u)
    ((path s t y (request s t input y os p)).addr.body:Z) =
      ((path s t w (request s t input w os p)).addr.body:Z) +
        4*changeAt s (coarse u) none := by
  intro y
  have hc : request s t input y os p = request s t input w os p :=
    congrArg Record.current (Signed.stable s t input os p w (coarse u))
  rw [hc]
  let q := plan s t input w os p
  have hd := Direct.delta (withRing s w.1) (keyErrors w.2.2) (request s t input w os p)
    w.2.1 (Stride.direction q) (coarse u) none
  have ht : coeff (request s t input w os p) (Stride.direction q) = 4 :=
    (Stride.direction_exists q).choose_spec.2 h
  rw [ht] at hd
  exact hd
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
