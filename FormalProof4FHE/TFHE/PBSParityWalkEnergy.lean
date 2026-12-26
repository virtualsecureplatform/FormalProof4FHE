module
public import FormalProof4FHE.TFHE.PBSParityWalkHalf
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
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

local notation "OK" => Greedy.cool σ t T R

theorem regular (h : OK) :
    PhaseSum.regular (Letters.sample k t) Letters.encode (1/2^5415) := by
  intro p
  have he : Sparse.budget σ t T true p R 2655 ≤ (3/8)^2 :=
    ((Finset.single_le_sum (f := fun j => Sparse.budget σ t T true j R 2655)
      (fun _ _ => Sparse.positive _ _ _ _ _ _ _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun b => ∑ j, Sparse.budget σ t T b j R 2655)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Sparse.positive _ _ _ _ _ _ _))
        (Finset.mem_univ true))).trans h
  rw [Sparse.budget,mul_comm ((2:ℝ)^_),←mul_assoc] at he
  refine (Letters.energy k t p).trans ?_
  exact (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^(2655+2758))).mp
    (he.trans (by norm_num))

theorem numeric :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 5 (272^2758) ≤ 1/2^4689 := by
  norm_num [PhaseSum.cost]

theorem strong (h : OK) (L : List (Cipher → Letters.Row))
    (hc : 10 ≤ L.count (Letters.row HalfWave.half)) (p : Z) (z u : Letters.Row) :
    PhaseSum.weight (Letters.sample k t) (Letters.state k) L p z u ≤ 1/2^4689 :=
  (PhaseSum.bound (Letters.sample k t) (Letters.state k) Letters.encode L
    (PhaseSum.parallel (ι := Site) (Letters.letter HalfWave.half)) 5 z _ (regular k t h)
    (by positivity) bound hc p u).trans numeric
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
