module
public import FormalProof4FHE.TFHE.PBSArcBatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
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

local notation "G" => bs.length
local notation "J" => issued t k f bs

def stop {v : ℕ} (C : Fin v → Cipher) :=
  (Greedy.short C ∨ Letters.event C (ParityWalk.menu v (ParityWalk.cutoff v))) ∨ found C

theorem both (hn : G ≤ 5517) (hg : 5325 ≤ G) (hl : Fiber.linked bs.reverse)
    (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (stop (J u))) ≤ flag (¬ OK) + (1/2^39 + 1/2^45 + 1/2^534) := by
  by_cases h : OK
  · have hu := ParityWalk.both k t f bs (by omega) hg hl hb
    rw [flag_false (not_not.mpr h),zero_add] at hu ⊢
    refine le_trans ?_ (add_le_add hu (batch k t f bs h hn hb))
    rw [←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
