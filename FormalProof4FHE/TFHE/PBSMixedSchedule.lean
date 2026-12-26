module
public import FormalProof4FHE.TFHE.PBSMixedNumeric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame)

def verify (b : ℕ) : List Cut → ℕ → Bool
  | [], d => Address.check d b
  | c::cs, d => c.verify d && verify b cs c.next

def total (b : ℕ) (copies : ℕ) : List Cut → ℚ
  | [] => 1/2^b
  | c::cs => copies*c.charge + total b copies cs

variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool)
variable {b d : ℕ} {cs : List Cut}

theorem layers (h : verify b cs d) :
    risk rows t z w i j d ≤ (total b 2 cs:ℝ) ∧
    risk rows t z z i i d ≤ (total b 1 cs:ℝ) := by
  induction cs generalizing d with
  | nil =>
    rw [verify] at h
    simp only [total,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    exact ⟨(terminal rows t z w i j d).trans (Address.checked h),
      (terminal rows t z z i i d).trans (Address.checked h)⟩
  | cons c cs ih =>
    rw [verify,Bool.and_eq_true] at h
    obtain ⟨hw,hs⟩ := h
    obtain ⟨h1,h2⟩ := ih hs
    have he := c.sound d hw
    simp only [Cut.verify,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨hd,hl,hn⟩ := hw.1.1.1
    rw [total,total]
    push_cast
    rw [one_mul,two_mul,add_assoc]
    exact ⟨(step rows t z w i j c.rate c.energy d c.next hn hd hl).trans
      (add_le_add he (add_le_add he h1)),
      (duplicate rows t z i c.rate c.energy d c.next hn hd hl).trans
        (add_le_add he h2)⟩
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
