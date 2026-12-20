module
public import FormalProof4FHE.TFHE.PBSPriorityCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Pivot (Site Col Slot col)
open Signed (Fingerprint marks fourLinear)

set_option exponentiation.threshold 8192

def labels (p : Prop) [Decidable p] := if p then 4 else 3
def letter (p : Prop) [Decidable p] (d : ℤ) := if p then (d+2).toNat else (d+1).toNat

theorem letter_bound (p : Prop) [Decidable p] (d : ℤ) (h : -2 ≤ d ∧ d < 2) :
    letter p d < labels p := by unfold letter labels;split <;> omega

abbrev Record (s : Finset Site) := ∀ j : Site, Fin (labels (j ∈ s))
def record (s : Finset Site) (x : Cipher) : Record s :=
  fun j => ⟨letter _ (Direct.digit j.1 j.2 x),letter_bound _ _ (Five.digit_range _ _ _)⟩

theorem tag (j : Site) (x : Cipher) :
    Parity.doubled x (col (upper j)) = Parity.bit (Direct.digit j.1 j.2 x) ⟨1,by decide⟩ :=
  Parity.value x _ _ _

theorem letter_inj {p : Prop} [Decidable p] (x y : ℤ) (hx : -2 ≤ x ∧ x < 2) (hy : -2 ≤ y ∧ y < 2)
    (he : letter p x = letter p y)
    (hh : Parity.bit x ⟨1,by decide⟩ = Parity.bit y ⟨1,by decide⟩) : x = y := by
  by_cases h : p
  · simp only [letter,h,ite_true] at he;omega
  simp only [letter,h,ite_false] at he
  obtain ⟨_,_⟩ := hx
  obtain ⟨_,_⟩ := hy
  interval_cases x <;> interval_cases y <;>
    first | rfl | omega | exact absurd hh (by decide +kernel)

theorem exact_record (cs : List Cipher) (x y : Cipher)
    (hx : (reduce cs).stuck x) (hy : (reduce cs).stuck y)
    (he : record (reduce cs).chosen x = record (reduce cs).chosen y) : marks x = marks y := by
  have h (j : Site) : letter (j ∈ (reduce cs).chosen) (Direct.digit j.1 j.2 x) =
      letter (j ∈ (reduce cs).chosen) (Direct.digit j.1 j.2 y) :=
    congrArg Fin.val (congrFun he j)
  have hh (j) (hj : j ∈ (reduce cs).chosen) :
      Parity.doubled x (col (upper j)) = Parity.doubled y (col (upper j)) := by
    have hp := h j
    rw [letter,letter,ite_eq_left hj,ite_eq_left hj] at hp
    have hu := Five.digit_range j.1 j.2 x
    have hv := Five.digit_range j.1 j.2 y
    rw [tag,tag,show Direct.digit j.1 j.2 x = Direct.digit j.1 j.2 y by omega]
  refine Pivot.equal_marks x y ?_
  rintro ⟨⟨i,r⟩,k⟩
  have hp := recover cs x y hx hy hh (i,r)
  rw [tag,tag] at hp
  rw [col,Signed.signed_slot,Signed.signed_slot,
    letter_inj _ _ (Five.digit_range i r x) (Five.digit_range i r y) (h (i,r)) hp]

theorem record_size (s : Finset Site) {k : ℕ} (h : s.card ≤ k) :
    (Fintype.card (Record s):ℝ) ≤ 2^5516 * (3/4)^(2758-k) := by
  have hn := (Finset.card_le_univ s).trans_eq sites
  have hp := count s 3 (4/3) (fun _ => 1) (fun j => labels (j ∈ s))
    (fun j => by by_cases hh : j ∈ s <;> norm_num [labels,hh])
  simp only [Finset.prod_const_one,mul_one] at hp
  refine hp.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
      (Nat.sub_le_sub_left h 2758)) (by positivity : (0:ℝ) ≤ 2^5516))
  rw [←div_le_iff₀ (by positivity : (0:ℝ) < (3/4)^(2758-s.card)),
    div_eq_mul_inv,←inv_pow,show ((3:ℝ)/4)⁻¹ = 4/3 by norm_num,
    mul_assoc,←pow_add,Nat.add_sub_of_le hn,←mul_pow]
  norm_num
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
