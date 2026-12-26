module
public import FormalProof4FHE.TFHE.PBSLevelSevenCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)
open Sparse (issued)
set_option exponentiation.threshold 150000
set_option maxRecDepth 8192

def found {n : ℕ} (cs : Fin n → Cipher) :=
  Letters.event cs (menu1 n) ∨ Letters.event cs (menu2 n)

def finer {n : ℕ} (cs : Fin n → Cipher) :=
  (TwoWeights.unpaid tuned cs).filter fun b => ¬ Quarter.grid 7 b

def heavy {n : ℕ} (cs : Fin n → Cipher) :=
  RelationBands.threshold n < Quarter.price (finer cs)

variable (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers) (bs : List Op)
local notation "σ" => secret (Prod.fst k)
local notation "R" => Prod.fst (Prod.snd k)
local notation "T" => Prod.snd (Prod.snd k)
local notation "op" => ((0,0) : Op)
local notation "OK" => Greedy.cool σ t T R
local notation "G" => bs.length
local notation "J" => issued t k f bs

theorem batch (h : OK) (hn : G ≤ 5517) (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (found (J u))) ≤ 1/2^82 := by
  have hx : ((menu1 G).card : ℝ) ≤ 2^22757 := by exact_mod_cast card_menu1 hn
  have hy : ((menu2 G).card : ℝ) ≤ 2^18234 := by exact_mod_cast card_menu2 hn
  have hu := Rotor.batch k t f bs (menu1 G) (b := 1/2^22840) fun q hq => by
    obtain ⟨r, M, V, W, hr, hl, hv, hw, hp⟩ := (Finset.mem_filter.mp hq).2
    exact (OrderMix.fixed k t f bs V W h hb q hr hl hv hw).trans hp
  have hv := Rotor.batch k t f bs (menu2 G) (b := 1/2^20038) fun q hq =>
    MixedCount.fixed k t f bs h hb q (Finset.mem_filter.mp hq).2
  refine le_trans ?_ ((add_le_add hu hv).trans ?_)
  · rw [←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  exact (add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
    (mul_le_mul_of_nonneg_right hy (by positivity))).trans (by norm_num)

def stop {v : ℕ} (C : Fin v → Cipher) := OrderBand.stop C ∨ found C

theorem both (hn : G ≤ 5517) (hg : 5325 ≤ G) (hl : Fiber.linked bs.reverse)
    (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (stop (J u))) ≤
      flag (¬ OK) + (1/2^39 + 1/2^45 + 1/2^534 + 1/2^73 + 10/2^56 + 1/2^82) := by
  by_cases h : OK
  · have hu := OrderBand.both k t f bs hn hg hl hb
    rw [flag_false (not_not.mpr h), zero_add] at hu ⊢
    refine le_trans ?_ (add_le_add hu (batch k t f bs h hn hb))
    rw [←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
