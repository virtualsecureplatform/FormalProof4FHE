module
public import FormalProof4FHE.TFHE.PBSColumnLawMix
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

theorem insert_vector (a : Fin n) (c : Cipher) (z : Fin n → Z) :
    vector s x (insert i S) U (Function.update V i z) a c =
      SliceCell.replace (vector s x S U V a c) i (z a) := by
  funext j
  by_cases h : j = i
  · subst j; simp [vector,SliceCell.replace]
  simp [vector,SliceCell.replace,h]

theorem fixed_vector (hi : i ∉ S) (a : Fin n) (c : Cipher) (d : Direction) :
    vector s x S (Function.update U i d) V a c =
      SliceCell.replace (vector s x S U V a c) i (answer s x i c d) := by
  funext j
  by_cases h : j = i
  · subst j; simp [vector,SliceCell.replace,hi]
  simp [vector,SliceCell.replace,h]

theorem after (z : Fin n → Z) :
    mixed s x R (insert i S) U (Function.update V i z) =
      fresh (info s x R S U V) (see s x i) z := by
  unfold mixed Transcript.fresh
  apply congrArg (fun f : Log n Cell → Log n Cell => play f)
  funext y a
  rw [insert_vector]
  rfl

theorem before (hi : i ∉ S) (d : Direction) :
    mixed s x R S (Function.update U i d) V =
      shared (info s x R S U V) (see s x i) (fun _ q => answer s x i q.1) d := by
  unfold mixed Transcript.shared
  apply congrArg (fun f : Log n Cell → Log n Cell => play f)
  funext y a
  rw [fixed_vector s x i S U V hi]
  rfl
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
