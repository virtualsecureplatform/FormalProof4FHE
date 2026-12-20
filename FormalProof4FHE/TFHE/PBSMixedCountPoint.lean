module
public import FormalProof4FHE.TFHE.PBSMixedCountWalk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Pivot (Site)
open Letters (places letter)
open PhaseSum (parallel)
open Five (Oct)
set_option exponentiation.threshold 200000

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


theorem fixed (h : OK) (hb : ∀ o ∈ bs, o = op)
    (q : Tuple bs.length) (hq : useful q) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤ 1/2^20038 := by
  obtain ⟨a,ha,hc,hu|⟨b,hb',hv⟩|⟨b,hb',hv⟩⟩ := hq
  · have he : ((pool q a).take 16).length = 16 := by rw [List.length_take]; omega
    refine le_trans (price k t f bs a _ h hb q ha ?_ ?_
      (selected q a (by omega)) (fun z => at_large z _ he (fun _ hh => (present q a _ hh).1))) broad
    · decide
    rw [List.length_append,List.length_replicate,he]
  · have hn : (1:C) ∉ List.replicate 22 b := by rcases hb' with rfl|rfl <;> decide
    have hs := extend q a _ 8 (by omega) hn (single q a b 22 hv)
    exact (price k t f bs a _ h hb q ha (by decide) (by simp)
      hs (fun z => at_third z b hb')).trans special
  have hn : (1:C) ∉ List.replicate 8 b := by rcases hb' with rfl|rfl <;> decide
  have hs := extend q a _ 22 hc hn (single q a b 8 hv)
  exact (price k t f bs a _ h hb q ha (by decide) (by simp)
    hs (fun z => at_inverse z b hb')).trans special
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
