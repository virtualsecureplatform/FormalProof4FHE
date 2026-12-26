module
public import FormalProof4FHE.TFHE.PBSOrderBandWeights
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderBand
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

theorem batch (h : OK) (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (found (J u))) ≤ 10/2^56 := by
  let P := fun (i : Fin 10) u => bought (J u) (7+i.val)
  have he (i : Fin 10) : (𝔼 u, flag (P i u)) ≤ 1/2^56 :=
    (any_list k t f bs h hb (spell (7+i.val)) _ (fun b => positive _ (spell _ b))).trans
      (sum_share G (by omega : 7 ≤ 7+i.val) (by omega))
  have hh := Four.sum_bound P he
  rw [Fintype.card_fin,Nat.cast_ofNat,mul_one_div] at hh
  exact hh

def stop {v : ℕ} (C : Fin v → Cipher) := LevelSix.stop C ∨ found C

theorem both (hn : G ≤ 5517) (hg : 5325 ≤ G) (hl : Fiber.linked bs.reverse)
    (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (stop (J u))) ≤
      flag (¬ OK) + (1/2^39 + 1/2^45 + 1/2^534 + 1/2^73 + 10/2^56) := by
  by_cases h : OK
  · have hu := LevelSix.both k t f bs hn hg hl hb
    rw [flag_false (not_not.mpr h),zero_add] at hu ⊢
    refine le_trans ?_ (add_le_add hu (batch k t f bs h hb))
    rw [←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
