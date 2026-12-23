module
public import FormalProof4FHE.TFHE.PBSParityWalkEdges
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

local notation "G" => bs.length
local notation "C" => issued t k f bs
local notation "H" => menu G (cutoff G)

theorem cheap (hn : G ≤ 2^40) (hb : ∀ o ∈ bs, o = op) (h : OK) :
    (𝔼 u, flag (Letters.event (C u) H)) ≤ 1/2^45 := by
  have hu : (Finset.card H:ℝ) ≤ 2^4644 := by exact_mod_cast card hn
  exact (cool_batch k t f bs h hb H (fun _ hh => (Finset.mem_filter.mp hh).2)).trans
    ((mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 1/2^4689)).trans (by norm_num))

theorem both (hn : G ≤ 2^40) (hg : 5325 ≤ G) (hl : Fiber.linked bs.reverse)
    (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (Greedy.short (C u) ∨ Letters.event (C u) H)) ≤
      flag (¬ OK) + (1/2^39 + 1/2^45) := by
  by_cases h : OK
  · rw [flag_false (not_not.mpr h),zero_add]
    refine le_trans ?_ (add_le_add (Greedy.rate_bound t k f bs h hl hg) (cheap k t f bs hn hb h))
    rw [←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
