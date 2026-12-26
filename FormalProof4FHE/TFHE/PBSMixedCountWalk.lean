module
public import FormalProof4FHE.TFHE.PBSMixedCountSelect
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


variable (a : C) (L : List C)

def useful (q : Tuple n) := ∃ a, odd a ∧ 45 ≤ (places q (point a)).card ∧
  (16 ≤ (pool q a).length ∨
    (∃ b, (b = 3 ∨ b = 61) ∧ 45 ≤ count q a b) ∨
    (∃ b, (b = 21 ∨ b = 43) ∧ 17 ≤ count q a b))

theorem broad :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 32 (46356162580665324^2758) ≤ 1/2^20038 := by
  norm_num [PhaseSum.cost]

theorem special :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) 30 (3101131736356392^2758) ≤ 1/2^20038 := by
  norm_num [PhaseSum.cost]

theorem price {r M : ℕ} (h : OK) (hb : ∀ o ∈ bs, o = op)
    (q : Tuple bs.length) (ha : odd a) (hr : 0 < r) (hl : L.length = r)
    (hs : supplied q a L) (hd : ∀ z, paths L z ≤ M) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤
      PhaseSum.cost (1/2^5415) (Fintype.card Z) r (M^2758) := by
  subst r
  have hm := bound L.get (M := M) (by rwa [List.ofFn_get])
  exact ShuffleSum.fixed k t f bs (input L.get a) h hb q hr (enough q a L ha hs)
    (transfer _ a ha hm)
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
