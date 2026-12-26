module
public import FormalProof4FHE.TFHE.PBSOrderBandWitness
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

theorem any_list (h : OK) (hb : ∀ o ∈ bs, o = op)
    {A : Type} [Fintype A] (v : A → Tuple G) (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (𝔼 u, flag (hit (J u) v w)) ≤ ∑ i, w i := by
  let P := fun i u => passes (v i) (w i) ∧ v i ∈ Harmonic.residual (requests (J u))
  have he (i) : (𝔼 u, flag (P i u)) ≤ w i := by
    by_cases hh : passes (v i) (w i)
    · obtain ⟨r,M,U,W,hr,hl,hu,hv,hp⟩ := hh
      exact (Finset.expect_le_expect fun _ _ => monoFlag And.right).trans
        ((OrderMix.fixed k t f bs U W h hb _ hr hl hu hv).trans hp)
    exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
      (flag_false (fun hx => hh hx.1)).trans_le (hw i)
  refine le_trans (b := 𝔼 u, ∑ i, flag (P i u)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => union_flags _
  rw [Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun _ _ => he _
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
