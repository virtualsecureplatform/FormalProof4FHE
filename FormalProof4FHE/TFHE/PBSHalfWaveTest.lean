module
public import FormalProof4FHE.TFHE.PBSHalfWaveOnly
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.HalfWave
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

variable (s : Setup stock) (x : Errors stock)
variable (R : Log n ColumnLaw.Cell → Fin n → Cipher) (P : Log n ColumnLaw.Cell → Prop)

/-- The relation is allowed to disappear on some records. The chosen
test may depend on all rounded words and starting cells. -/
theorem transfer (h : Prior R)
    (hp : ∀ y, P y → Harmonic.residual (requests (R y)) ⊆ {all n}) :
    |(𝔼 W, flag (P (ColumnLaw.rotation s x R W))) -
      (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z)))| ≤
      630/16^n := by
  refine (Harmonic.compare s x R P h (A := {all n}) hp).trans_eq ?_
  rw [Harmonic.weight,Finset.sum_singleton,full.2,mul_one_div]

/-- For this actual singular list of ciphertext requests, every
rounded-record event has a small absolute comparison error. -/
theorem rounded (P : Log 13 ColumnLaw.Cell → Prop) :
    |(𝔼 W, flag (P (ColumnLaw.rotation s x (fun _ => tape) W))) -
      (𝔼 z, flag (P (Transcript.fresh (fun _ => tape) (ColumnLaw.observe s x) z)))| ≤
      1/2^42 := by
  have h : Prior (fun _ : Log 13 ColumnLaw.Cell => tape) := fun _ _ _ _ => rfl
  refine (transfer s x (fun _ => tape) P h (fun _ _ => singleton.le)).trans ?_
  norm_num
end Circuit.HalfWave
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
