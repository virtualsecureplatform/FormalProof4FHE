module
public import FormalProof4FHE.TFHE.PBSLettersScale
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

def sample (p : Z) := Sparse.query σ t T true p R 0

def state (a : Cipher) := Response.lowPhase S E a 0

def maximum (s : Setup stock) (r : RowWords) (V : RingTape) :=
  ∑ p, Pair.cost s t r true p V

def valid := maximum t σ T R ≤ 1/2^5380

theorem energy (p : Z) :
    Pair.energy (fun u => encode (sample k t p u)) ≤ Pair.cost σ t T true p R := by
  refine le_trans ?_ (Pair.signed_energy σ t T true p R 0)
  rw [←Pair.collision,←Pair.collision]
  exact Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => monoFlag fun h => recover _ _ h

theorem regular (h : valid k t) :
    PhaseSum.regular (sample k t) encode (1/2^5380) := by
  intro p
  refine (energy k t p).trans (?_ : Pair.cost σ t T true p R ≤ _)
  exact (Finset.single_le_sum (f := fun q => Pair.cost σ t T true q R)
    (fun _ _ => Pair.nonneg _ _ _ _ _ _) (Finset.mem_univ p)).trans h
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
