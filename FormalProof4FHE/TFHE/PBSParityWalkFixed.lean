module
public import FormalProof4FHE.TFHE.PBSParityWalkEnergy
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

open Harmonic (Tuple requests)
open Sparse (issued)
variable (f : Hybrid.Registers)
variable {n : ℕ} (cs : Fin n → Cipher) (q : Tuple n)

local notation "op" => ((0,0) : Op)
local notation "X" => Hybrid.query f op
variable (bs : List Op)

set_option maxRecDepth 8192

local notation "OK" => Greedy.cool σ t T R

def repeated := 11 ≤ (Letters.places q HalfWave.half).card

theorem enough (q : Tuple (n+1)) (h : repeated q) :
    10 ≤ (Letters.weights q).count (Letters.row HalfWave.half) := by
  have hc := (show 11 ≤ _ from h).trans (Letters.number q HalfWave.half)
  rw [List.ofFn_succ,List.count_cons] at hc
  unfold Letters.weights
  split at hc <;> omega

theorem fixed (h : OK) (hb : ∀ o ∈ bs, o = op)
    (q : Tuple bs.length) (hq : repeated q) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤ 1/2^4689 := by
  cases bs with
  | nil =>
    simp [repeated,Letters.places] at hq
  | cons o bs =>
    obtain ⟨rfl,ht⟩ := List.forall_mem_cons.mp hb
    have hh := enough (n := bs.length) q hq
    refine le_trans (b := 𝔼 u, flag (0 + Letters.total (issued t k f (op::bs) u) q = 0)) ?_ ?_
    · exact Finset.expect_le_expect fun u _ => monoFlag fun hi =>
        (zero_add _).trans (Letters.vanish _ _ hi)
    rw [Letters.law k t f bs ht]
    exact strong k t h (Letters.weights q) hh _ _ _
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
