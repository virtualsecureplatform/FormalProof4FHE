module
public import FormalProof4FHE.TFHE.PBSOctSumCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OctSum
open Double Triple.Dormant Transcript Harmonic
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

open Letters (ways oct letter row encode sample state valid places weights vanish total Row)

set_option exponentiation.threshold 100000 in
theorem numeric :
    PhaseSum.cost (1/2^5380) (Fintype.card Z) 15 (35770280^2758) ≤ 1/2^11250 := by
  norm_num [PhaseSum.cost]

set_option maxRecDepth 8192 in
theorem strong (h : Letters.valid k t) (L : List (Cipher → Letters.Row)) (a : Z)
    (ha : ¬Quarter.low a) (hc : 30 ≤ L.count (Letters.row a)) (p : Z) (z u : Letters.Row) :
    PhaseSum.weight (Letters.sample k t) (Letters.state k) L p z u ≤ 1/2^11250 :=
  (PhaseSum.bound (Letters.sample k t) (Letters.state k) Letters.encode L (PhaseSum.parallel (ι := Site) (Letters.letter a)) 15 z (35770280^2758) (Letters.regular k t h)
    (by positivity) (bound a ha) hc p u).trans numeric
end Circuit.OctSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
