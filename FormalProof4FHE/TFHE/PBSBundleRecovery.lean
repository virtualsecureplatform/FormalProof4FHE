module
public import FormalProof4FHE.TFHE.PBSBundleLetters
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)

open Priority (upper)

/-- In a stalled row the recorded tags recover every unrecorded tag.
Only the lowest digit may still vary within a tag. -/
theorem recover (cs : List Cipher) (x y : Cipher)
    (hx : (Priority.reduce cs).stuck x) (hy : (Priority.reduce cs).stuck y)
    (he : record (Priority.reduce cs).chosen x = record (Priority.reduce cs).chosen y) (j : Site) :
    binary (Direct.digit j.1 j.2 x) = binary (Direct.digit j.1 j.2 y) ∧
    (j.2 ≠ bottom → Direct.digit j.1 j.2 x = Direct.digit j.1 j.2 y) := by
  have h (l : Site) : letter l.2 (l ∈ (Priority.reduce cs).chosen) (Direct.digit l.1 l.2 x) =
      letter l.2 (l ∈ (Priority.reduce cs).chosen) (Direct.digit l.1 l.2 y) :=
    congrArg Fin.val (congrFun he l)
  have hh (l) (hl : l ∈ (Priority.reduce cs).chosen) :
      Parity.doubled x (col (upper l)) = Parity.doubled y (col (upper l)) := by
    rw [Priority.tag,Priority.tag,bit_iff _ _ (Five.digit_range _ _ _) (Five.digit_range _ _ _)]
    exact selected _ _ hl _ _ (Five.digit_range _ _ _) (Five.digit_range _ _ _) (h l)
  have hp := Priority.recover cs x y hx hy hh j
  rw [Priority.tag,Priority.tag] at hp
  refine ⟨(bit_iff _ _ (Five.digit_range _ _ _) (Five.digit_range _ _ _)).mp hp,fun hj => ?_⟩
  apply Priority.letter_inj (p := j ∈ (Priority.reduce cs).chosen) _ _
    (Five.digit_range _ _ _) (Five.digit_range _ _ _) _ hp
  simpa only [letter,hj,ite_false] using h j

open Four (Pack RowNo fieldsOf bucket)

theorem upper_fields (X Y : Pack) (h : ∀ r : RowNo, r.val ≠ 0 →
    fieldsOf X r = fieldsOf Y r) : X.val / 4 = Y.val / 4 := by
  have a := congrArg Fin.val (h 1 (by decide))
  have b := congrArg Fin.val (h 2 (by decide))
  have c := congrArg Fin.val (h 3 (by decide))
  have d := congrArg Fin.val (h 4 (by decide))
  have e := congrArg Fin.val (h 5 (by decide))
  have f := congrArg Fin.val (h 6 (by decide))
  norm_num [fieldsOf] at a b c d e f
  omega

def start (i : Suffix) (x : Cipher) :=
  (bucket (Five.word i x)).val / 4 * 4 + binary (Direct.digit i bottom x)

theorem same (cs : List Cipher) (x y : Cipher)
    (hx : (Priority.reduce cs).stuck x) (hy : (Priority.reduce cs).stuck y)
    (he : record (Priority.reduce cs).chosen x = record (Priority.reduce cs).chosen y) (i : Suffix) :
    start i x = start i y := by
  unfold start
  rw [(recover cs x y hx hy he (i,bottom)).1]
  refine congrArg (fun n => n*4+binary (Direct.digit i bottom y)) (upper_fields _ _ ?_)
  intro r hr
  have hh : ksDigit stock (Five.word i x) r = ksDigit stock (Five.word i y) r :=
    (recover cs x y hx hy he (i,r)).2 (fun h => hr (congrArg Fin.val h))
  rw [Four.field_eq,Four.field_eq] at hh
  apply Fin.ext
  omega
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
