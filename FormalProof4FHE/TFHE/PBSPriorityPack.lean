module
public import FormalProof4FHE.TFHE.PBSPrioritySelect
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

open Pivot (parts)
def radix (p : Prop) [Decidable p] (s : Finset Slot) :=
  if p then (if s.card = 0 then 2 else 4) else Pivot.radix s

/-- A selected magnitude-two column has only two possible values.
Other slots use the ternary encoding until both are known. -/
def pack (p : Prop) [Decidable p] (s : Finset Slot) (d : ℤ) :=
  if p then (if s.card = 0 then if d = -2 then 1 else 0 else (d+2).toNat)
  else Pivot.pack s d

theorem valid_pack (p : Prop) [Decidable p] (s : Finset Slot) (d : ℤ)
    (h : -2 ≤ d ∧ d < 2) : pack p s d < radix p s := by
  unfold pack radix
  split
  · split_ifs <;> omega
  exact Pivot.packing _ _ h

theorem fixed_upper {p : Prop} [Decidable p] (hp : p) (s : Finset Slot) (d e : ℤ)
    (hd : -2 ≤ d ∧ d < 2) (he : -2 ≤ e ∧ e < 2)
    (h : pack p s d = pack p s e) : Five.valueAt d 1 = Five.valueAt e 1 := by
  rw [pack,pack,ite_eq_left hp,ite_eq_left hp] at h
  split at h
  · obtain ⟨_,_⟩ := hd
    obtain ⟨_,_⟩ := he
    interval_cases d <;> interval_cases e <;> first | rfl | contradiction
  rw [show d = e by omega]

theorem fixed_slot {p : Prop} [Decidable p] (s : Finset Slot) (d e : ℤ)
    (hd : -2 ≤ d ∧ d < 2) (he : -2 ≤ e ∧ e < 2)
    (h : pack p s d = pack p s e) (j : Slot) (hj : j ∈ s) :
    Five.valueAt d j.val = Five.valueAt e j.val := by
  rw [pack,pack] at h
  split at h
  · have hn := (Finset.card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)).ne'
    rw [ite_eq_right hn,ite_eq_right hn] at h
    rw [show d = e by omega]
  exact Pivot.response _ _ _ hd he h j hj

abbrev Data (s : Finset Site) (u : Finset Col) :=
  ∀ j : Site, Fin (radix (j ∈ s) (parts u j))

def encode (s : Finset Site) (u : Finset Col) (x : Cipher) : Data s u :=
  fun j => ⟨pack _ _ (Direct.digit j.1 j.2 x),valid_pack _ _ _ (Five.digit_range _ _ _)⟩

theorem agree {s : Finset Site} {u : Finset Col} {x y : Cipher} (h : encode s u x = encode s u y) :
    ∀ j ∈ coordinates s ∪ u, marks x (col j) = marks y (col j) := by
  intro j hj
  rcases Finset.mem_union.mp hj with hj|hj
  · obtain ⟨⟨i,r⟩,hm,rfl⟩ := Finset.mem_image.mp hj
    rw [upper,col,Signed.signed_slot,Signed.signed_slot]
    exact congrArg (fun a : ℤ => (a:Signed.Residue)) (fixed_upper hm (parts u (i,r)) _ _
      (Five.digit_range i r x) (Five.digit_range i r y) (congrArg Fin.val (congrFun h (i,r))))
  obtain ⟨⟨i,r⟩,k⟩ := j
  rw [col,Signed.signed_slot,Signed.signed_slot]
  exact congrArg (fun a : ℤ => (a:Signed.Residue)) (fixed_slot (p := (i,r) ∈ s) (parts u (i,r)) _ _
    (Five.digit_range i r x) (Five.digit_range i r y) (congrArg Fin.val (congrFun h (i,r))) k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
