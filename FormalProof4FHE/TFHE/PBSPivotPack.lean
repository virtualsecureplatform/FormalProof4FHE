module
public import FormalProof4FHE.TFHE.PBSPivotRows
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber

abbrev Slot := Fin (halfStep stock.ksBits)

def parts (U : Finset Col) (j : Site) : Finset Slot :=
  Finset.univ.filter fun k => (j,k) ∈ U

def radix (s : Finset Slot) : ℕ := if s.card = 0 then 1 else if s.card = 1 then 3 else 4

/-- A single slot holds a ternary response. When both slots are
observed, they together encode one balanced base-four digit. -/
def pack (s : Finset Slot) (d : ℤ) : ℕ :=
  if h : s.Nonempty then
    if s.card = 1 then (Five.valueAt d h.choose.val + 1).toNat else (d+2).toNat
  else 0

theorem packing (s : Finset Slot) (d : ℤ) (h : -2 ≤ d ∧ d < 2) : pack s d < radix s := by
  unfold pack radix
  split
  next he =>
    rw [ite_eq_right (ne_of_gt (Finset.card_pos.mpr he))]
    have hu := Five.sign_bound d he.choose.val
    rw [abs_le] at hu
    split <;> omega
  split_ifs <;> omega

theorem response (s : Finset Slot) (d e : ℤ) (hd : -2 ≤ d ∧ d < 2)
    (he : -2 ≤ e ∧ e < 2) (h : pack s d = pack s e) (k : Slot) (hk : k ∈ s) :
    Five.valueAt d k.val = Five.valueAt e k.val := by
  have hn : s.Nonempty := ⟨k,hk⟩
  rw [pack,pack,dite_eq_left hn,dite_eq_left hn] at h
  split at h
  next hc =>
    have hf : hn.choose = k := Finset.card_le_one.mp hc.le _ hn.choose_spec _ hk
    rw [hf] at h
    have hu := Five.sign_bound d k.val
    have hv := Five.sign_bound e k.val
    rw [abs_le] at hu hv
    omega
  rw [show d = e by omega]

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
