module
public import FormalProof4FHE.TFHE.PBSLettersDot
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

local notation "op" => ((0,0) : Op)
local notation "X" => Hybrid.query f op
variable (bs : List Op)

def weights (q : Tuple (n+1)) : List (Cipher → Row) :=
  List.ofFn fun j : Fin n => row (q j.succ)

theorem push (u : Vector) :
    Hybrid.query (Sparse.next t k f op u) op = sample k t (state k X) u := by
  rw [Sparse.joined t k f op op (by left;rfl)]
  rfl

theorem split (q : Tuple (op::bs).length) (u : Vector) (v : Fin bs.length → Vector) :
    total (issued t k f (op::bs) (Fin.cons u v)) q =
      row (q 0) X + total (issued t k (Sparse.next t k f op u) bs v) (Fin.tail q) := by
  refine (Fin.sum_univ_succ (fun j : Fin (bs.length+1) =>
    row (q j) (issued t k f (op::bs) (Fin.cons u v) j))).trans ?_
  rw [Sparse.head,total]
  simp only [Sparse.tail,Fin.cons_zero,Fin.tail_cons]
  rfl
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
