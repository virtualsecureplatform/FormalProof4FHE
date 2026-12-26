module
public import FormalProof4FHE.TFHE.PBSRotorPlaces
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open Letters (places letter)
open PhaseSum (parallel)
open Five (Oct)
set_option exponentiation.threshold 150000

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

set_option maxRecDepth 8192

local notation "OK" => Greedy.cool σ t T R


def times (b : C) := if b = 2 ∨ b = 30 then 25 else 9

def rich := ∃ a b : C, odd a ∧ 31 ≤ (places q (point a)).card ∧
  2 ≤ b.val ∧ b.val ≤ 30 ∧ times b ≤ (places q (point (a*b))).card

theorem far :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 19 (2620000000^2758) ≤ 1/2^16291 := by
  norm_num [PhaseSum.cost]

theorem near :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 18 (645833859^2758) ≤ 1/2^16291 := by
  norm_num [PhaseSum.cost]

theorem single :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 15 (35770280^2758) ≤ 1/2^11780 := by
  norm_num [PhaseSum.cost]
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
