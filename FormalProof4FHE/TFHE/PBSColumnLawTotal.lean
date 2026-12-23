module
public import FormalProof4FHE.TFHE.PBSColumnLawCross
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ColumnLaw
open Double Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : Columns) (V : Draw n)

variable (P : Log n Cell → Prop) {δ : ℝ}

/-- Sum over columns, keeping the same observable test at every cut.
There is no factor for the number of subsets of columns. -/
theorem total (h : Prior R) (hδ : 0 ≤ δ) (hp : ∀ y, P y → covered s x (R y) y δ) :
    (𝔼 U, 𝔼 V, flag (P (mixed s x R S U V))) ≤
      (𝔼 U, 𝔼 V, flag (P (mixed s x R ∅ U V))) + S.card * (4096^n * δ) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    refine (exchange (fun U V => flag (P (mixed s x R (insert i S) U V)))
      (fun U V => flag (P (mixed s x R S U V))) i
      (fun U V => cross s x i R S U V P h hi hδ hp)).trans ?_
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact add_le_add ih le_rfl

def rotation (W : SwitchMasks) :=
  play (fun y a => observe s x (R y a) (mask s x (R y a) W))

theorem zero : mixed s x R ∅ U V = rotation s x R (columns.symm U) := by
  unfold mixed rotation
  apply congrArg (fun f : Log n Cell → Log n Cell => play f)
  funext y a
  apply congrArg (observe s x _)
  funext i
  rw [affine]
  simp only [vector,Finset.notMem_empty,↓reduceIte,answer]
  rfl

def transpose : Draw n ≃ (Fin n → Vector) where
  toFun V a i := V i a
  invFun U i a := U a i
  left_inv _ := rfl
  right_inv _ := rfl

theorem full : mixed s x R Finset.univ U V = Transcript.fresh R (observe s x) (transpose V) := by
  unfold mixed Transcript.fresh
  apply congrArg (fun f : Log n Cell → Log n Cell => play f)
  funext y a
  apply congrArg (observe s x _)
  funext i
  simp only [vector,Finset.mem_univ,↓reduceIte]
  rfl
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
