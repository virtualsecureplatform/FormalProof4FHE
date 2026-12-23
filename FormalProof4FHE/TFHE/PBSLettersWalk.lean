module
public import FormalProof4FHE.TFHE.PBSLettersLaw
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

theorem numeric :
    PhaseSum.cost (1/2^5380) (Fintype.card Z) 4 (28^2758) ≤ 1/2^8192 := by
  norm_num [PhaseSum.cost]

theorem strong (h : valid k t) (L : List (Cipher → Row)) (a : Z)
    (ha : ¬Quarter.low a) (hc : 8 ≤ L.count (row a)) (p : Z) (z u : Row) :
    PhaseSum.weight (sample k t) (state k) L p z u ≤ 1/2^8192 :=
  (PhaseSum.bound (sample k t) (state k) encode L _ 4 z _ (regular k t h)
    (by positivity) (bound a ha) hc p u).trans numeric
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
