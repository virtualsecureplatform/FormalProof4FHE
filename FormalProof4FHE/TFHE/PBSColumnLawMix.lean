module
public import FormalProof4FHE.TFHE.PBSColumnLawSwap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ColumnLaw
open Double Triple.Dormant Transcript
abbrev Cell := Fin 2048 × Merge.Off
abbrev Columns := RoundIdx → Direction
abbrev Draw (n : ℕ) := RoundIdx → Fin n → Z

variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : Columns) (V : Draw n)

def observe (c : Cipher) (u : Vector) := Seam.frame s (Response.lowPhase s x c 0) u

def answer (c : Cipher) (d : Direction) :=
  mask s x c 0 i + coeff c d

def vector (a : Fin n) (c : Cipher) : Vector :=
  fun j => if j ∈ S then V j a else answer s x j c (U j)

/-- Columns outside S always use the same key material, across all
steps. Columns in S are finite comparison coordinates. -/
def mixed := play (fun y a => observe s x (R y a) (vector s x S U V a (R y a)))

def info (y : Log n Cell) (a : Fin n) : Cipher × Vector :=
  (R y a,vector s x S U V a (R y a))

theorem predictable (h : Prior R) : Prior (info s x R S U V) := by
  intro v w a he
  rw [info,info,h v w a he]

def see (d : Cipher × Vector) (w : Z) :=
  SliceCell.read s (Response.lowPhase s x d.1 0) d.2 i w

def tag (d : Cipher × Vector) (w : Z) :=
  SliceCell.label s (Response.lowPhase s x d.1 0) d.2 i w

theorem tag_eq (d : Cipher × Vector) (v w : Z) :
    tag s x i d v = tag s x i d w → see s x i d v = see s x i d w :=
  SliceCell.recover s _ d.2 i
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
