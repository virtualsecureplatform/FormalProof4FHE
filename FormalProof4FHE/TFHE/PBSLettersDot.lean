module
public import FormalProof4FHE.TFHE.PBSLettersWalk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

variable (k : Response.Fixed) (t : Twiddles)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)

open Harmonic (Tuple requests)
open Sparse (issued)
variable (f : Hybrid.Registers)
variable {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

def total := ∑ j, row (q j) (cs j)

theorem slot (a : Cipher) (i : Site) (b : Bool) :
    coeff a (singleRow i.1 i.2 (Rectangle.slotAt b) 1) =
      (Five.valueAt (value (encode a i)) (if b then 1 else 0) : Z) := by
  rw [actual,single_eq,Five.valueAt]
  cases b <;> simp only [Rectangle.slotAt] <;> split <;> simp

theorem vanish (hq : q ∈ Harmonic.residual (requests cs)) : total cs q = 0 := by
  have hh := ((Harmonic.mem _ _).mp hq).2
  funext i
  have hx := hh (singleRow i.1 i.2 (Rectangle.slotAt false) 1)
  have hy := hh (singleRow i.1 i.2 (Rectangle.slotAt true) 1)
  simp only [Harmonic.dot,requests,slot _ i _,Bool.false_eq_true,ite_false,ite_true] at hx hy
  apply Prod.ext
  · simp only [total,Finset.sum_apply,Prod.fst_sum,row,PhaseSum.parallel,Function.comp_apply,
      letter,raw,Pi.zero_apply,Prod.fst_zero]
    exact hx
  simp only [total,Finset.sum_apply,Prod.snd_sum,row,PhaseSum.parallel,Function.comp_apply,
    letter,raw,Pi.zero_apply,Prod.snd_zero]
  exact hy
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
