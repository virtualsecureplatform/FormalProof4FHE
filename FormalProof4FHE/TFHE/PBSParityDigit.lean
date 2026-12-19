module
public import FormalProof4FHE.TFHE.PBSParityColumns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Pivot (Site Col Slot col parts total_size)
open Signed (marks Fingerprint)

def bit (d : ℤ) (k : Slot) := (2:Signed.Residue) * (Five.valueAt d k.val:Signed.Residue)

theorem value (x : Cipher) (i : Suffix) (r : Fin stock.ksRows) (k : Slot) :
    doubled x (col ((i,r),k)) = bit (Direct.digit i r x) k := by
  rw [doubled]
  exact congrArg (fun u => 2 * u) (Signed.signed_slot x i r k)

theorem decode (a b : ℤ) (ha : -2 ≤ a ∧ a < 2) (hb : -2 ≤ b ∧ b < 2)
    (h : ∀ k, bit a k = bit b k) (hs : a = 1 ↔ b = 1) : a = b := by
  have hx := h ⟨0,by decide⟩
  have hy := h ⟨1,by decide⟩
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  interval_cases a <;> interval_cases b <;>
    first | rfl | exact absurd hx (by decide +kernel) |
      exact absurd hy (by decide +kernel) | omega

def radix (s : Finset Slot) : ℕ := if s.card = 0 then 2 else if s.card = 1 then 3 else 4

/-- With no pivot slot, retain the sign ambiguity. With one, store
the parity of the chosen slot and distinguish +1 by a third symbol. -/
def code (s : Finset Slot) (d : ℤ) : ℕ :=
  if h : s.Nonempty then
    if s.card = 1 then if d = 1 then 2 else (bit d h.choose).val / 2
    else (d+2).toNat
  else if d = 1 then 1 else 0

theorem valid (s : Finset Slot) (d : ℤ) (h : -2 ≤ d ∧ d < 2) : code s d < radix s := by
  unfold code radix
  split
  next he =>
    rw [ite_eq_right (ne_of_gt (Finset.card_pos.mpr he))]
    have hl := (bit d he.choose).val_lt
    change _ < 4 at hl
    split_ifs <;> omega
  split_ifs <;> omega
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
