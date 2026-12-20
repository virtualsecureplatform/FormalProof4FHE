module
public import FormalProof4FHE.TFHE.PBSPinnedPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} (P : ι → ℕ) (C : Cells)
open scoped Classical

def earlier (b : Book) (n i : ℕ) : Prop :=
  i < n → ready P b.log (n-1-i) (b.log (n-1-i))

theorem before {L : HistoryLog} {j n : ℕ} (h : j ≤ n) (c y : Cipher) :
    ready P (Function.update L n y) j c ↔ ready P L j c := by
  have he (J : Sites) (D : Directions) :
      entries J D (Function.update L n y) j ↔ entries J D L j := by
    unfold entries
    refine forall_congr' fun i => forall_congr' fun l => forall_congr' fun hl => ?_
    rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hl h))]
  simp only [ready,he]

variable (n : ℕ) (a : Option (Fin 2048)) (b : Book) (V : SwitchMasks)

theorem latest :
    earlier P (write t k n o a b V) (n+1) 0 ↔ enabled P n o b := by
  simp only [earlier,write,Nat.zero_lt_succ,forall_const,Nat.add_sub_cancel,Nat.sub_zero,
    Function.update_self,enabled,before P le_rfl]

theorem prior (i : ℕ) :
    earlier P (write t k n o a b V) (n+1) (i+1) ↔ earlier P b n i := by
  simp only [earlier,write,Nat.succ_lt_succ_iff,Nat.add_sub_cancel]
  refine forall_congr' fun hi => ?_
  have hj : n-(i+1) < n := by omega
  rw [Function.update_of_ne hj.ne,before P hj.le,show n-(i+1) = n-1-i by omega]

theorem newest :
    (write t k n o a b V).regs 0 =
      Hybrid.ciphertext t k (fix a (frameAt t k o b V)) := rfl

theorem preceding (i : ℕ) :
    (write t k n o a b V).regs (i+1) = b.regs i := rfl
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
