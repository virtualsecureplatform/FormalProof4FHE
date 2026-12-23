module
public import FormalProof4FHE.TFHE.PBSParityAdaptive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Folded (price positive risk)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (f : RingTape → Hybrid.Registers)

def charge (m : ℕ) := 209/28 * price m

theorem charge_nonneg (m : ℕ) : 0 ≤ charge m :=
  mul_nonneg (by norm_num) (Folded.positive _).le

theorem step {m : ℕ} (hm : m+1 ≤ 5516) : charge m + price (m+1) = charge (m+1) := by
  have h := Folded.geometric (g := m+1) (by omega) hm
  rw [Folded.risk,Folded.risk,Nat.add_sub_cancel,Nat.add_sub_cancel,add_assoc] at h
  exact add_left_cancel h

def disrupted (w : Sample) (g : Hybrid.Registers) (a : Op) (tail : List Op) :=
  active (Hybrid.query g a) ∧ ¬History.independent (prior s t g w (tail ++ [a]))

theorem extend (w : Sample) (g : Hybrid.Registers) (a o p : Op) (os : List Op)
    (h : disrupted s t w g a (o::os)) (ps : List Op) (he : os ++ [a] = p::ps) :
    disrupted s t w g a os ∨ lost s t g ps p o w := by
  refine or_iff_not_imp_left.mpr fun hx => ?_
  have hi := not_not.mp (show ¬¬History.independent (prior s t g w (os ++ [a])) from
    fun hh => hx ⟨h.1,hh⟩)
  rw [he] at hi
  have hn := h.2
  rw [List.cons_append,he,prior,History.independent] at hn
  exact ⟨hi.1,fun hf => hn ⟨hf,hi⟩⟩
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
