module
public import FormalProof4FHE.TFHE.PBSLettersBatch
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

variable (rows : RowLaws stock) (bits : Fin (n+1) → Bool)

def chance (A : Finset (Tuple bs.length)) :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    𝔼 u, flag (event (issued t a.1 (Hybrid.input bits a) bs u) A)

theorem all (hb : ∀ o ∈ bs, o = op) (A : Finset (Tuple bs.length))
    (ha : ∀ q ∈ A, repeated q) :
    chance t bs rows bits A ≤ 1/2^69 + A.card * (1/2^8192) := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    union a.1 t (Hybrid.input bits a) bs hb A ha)
  rw [Hybrid.mean_add,Logged.normalized] at hh
  exact hh.trans (add_le_add (rare t rows n) le_rfl)
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
