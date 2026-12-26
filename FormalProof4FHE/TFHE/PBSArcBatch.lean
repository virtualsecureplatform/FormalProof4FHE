module
public import FormalProof4FHE.TFHE.PBSArcCover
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

theorem batch (h : OK) (hn : G ≤ 5517) (hb : ∀ o ∈ bs, o = op) :
    (𝔼 u, flag (found (J u))) ≤ 1/2^534 := by
  have hs : ((Sixteenth.menu G).card:ℝ) ≤ 2^10990 := by exact_mod_cast Sixteenth.card hn
  have hx : ((menu G).card:ℝ) ≤ 2^15756 := by exact_mod_cast card hn
  have hy : ((rare G).card:ℝ) ≤ 2^11150 := by exact_mod_cast cheap hn
  have he := Rotor.batch k t f bs (Sixteenth.menu G)
    (fun q hq => Rotor.once k t f bs h hb q (Finset.mem_filter.mp hq).2)
  have hu := Rotor.batch k t f bs (menu G)
    (fun q hq => Rotor.fixed k t f bs h hb q (Finset.mem_filter.mp hq).2)
  have hv := Rotor.batch k t f bs (rare G)
    (fun q hq => Rotor.once k t f bs h hb q (Finset.mem_filter.mp hq).2)
  refine le_trans ?_ ((add_le_add he (add_le_add hu hv)).trans ?_)
  · rw [←Finset.expect_add_distrib,←Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => (flag_union id).trans (add_le_add le_rfl (flag_union id))
  exact (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
      (mul_le_mul_of_nonneg_right hy (by positivity)))).trans (by norm_num)
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
