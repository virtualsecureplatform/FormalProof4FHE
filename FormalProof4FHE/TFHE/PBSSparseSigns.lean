module
public import FormalProof4FHE.TFHE.PBSSparseSupport
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
open Harmonic (requests Tuple)
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (k : Tuple n)

open Signed (Fingerprint marks)
open Pivot (Site)

set_option exponentiation.threshold 8192

abbrev Signs := Site → Bool
abbrev Bits := Direction → ZMod 2

def sign (z : ℤ) := decide (z = -1)

def signs (x : Cipher) : Signs :=
  fun p => sign (Direct.digit p.1 p.2 x)

theorem sign_count : Fintype.card Signs = 2^2758 := by
  simp only [Signs,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Site]
  rfl

theorem recover {a b : ℤ} (ha : -2 ≤ a ∧ a < 2) (hb : -2 ≤ b ∧ b < 2)
    (hs : sign a = sign b)
    (h : ∀ i, Rectangle.bit a i = Rectangle.bit b i) : a = b := by
  have hl := h false
  have hu := h true
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  interval_cases a <;> interval_cases b <;>
    first | rfl | exact absurd hs (by decide +kernel) |
      exact absurd hl (by decide +kernel) | exact absurd hu (by decide +kernel)

theorem read (x : Cipher) (i : Suffix) (r : Fin stock.ksRows) (b : Bool) :
    bitRow x (singleRow i r (Rectangle.slotAt b) 1) = Rectangle.bit (Direct.digit i r x) b := by
  refine Eq.trans ?_ (Rectangle.encode _ (Five.digit_range i r x) b)
  rw [bitRow,single_eq,Five.valueAt]
  split <;> simp

theorem entry (c e : Cipher) (hp : bitRow c = bitRow e) (hs : signs c = signs e)
    (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r c = Direct.digit i r e := by
  refine recover (Five.digit_range i r c) (Five.digit_range i r e)
    (congrFun hs (i,r)) (fun b => ?_)
  exact (read c i r b).symm.trans ((congrFun hp _).trans (read e i r b))

theorem sign_inj (c e : Cipher) (hp : bitRow c = bitRow e) (hs : signs c = signs e) :
    marks c = marks e := by
  apply Pivot.equal_marks
  rintro ⟨⟨i,r⟩,l⟩
  rw [Pivot.col,Signed.signed_slot,Signed.signed_slot,entry c e hp hs i r]

/-- One bit per site is enough to lift the parity responses back to
all signed responses on the actual word domain. -/
def liftMap (p : Bits) (z : Signs) : Fingerprint :=
  if h : ∃ c : Cipher, bitRow c = p ∧ signs c = z then marks h.choose else 0

theorem lifts (c : Cipher) : liftMap (bitRow c) (signs c) = marks c := by
  have h : ∃ a, bitRow a = bitRow c ∧ signs a = signs c := ⟨c,rfl,rfl⟩
  rw [liftMap,dite_eq_left h]
  exact sign_inj _ _ h.choose_spec.1 h.choose_spec.2
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
