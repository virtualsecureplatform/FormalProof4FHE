module
public import FormalProof4FHE.TFHE.PBSRotorDouble
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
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


theorem fixed (h : OK) (hb : ∀ o ∈ bs, o = op)
    (q : Tuple bs.length) (hq : rich q) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤ 1/2^16291 := by
  obtain ⟨a,b,ha,hc,hl,hu,hh⟩ := hq
  by_cases hx : b = 2 ∨ b = 30
  · have hm : checker 645833859 6 12 b := by
      rcases hx with rfl|rfl
      · exact check2
      exact check30
    rw [times,ite_eq_left hx] at hh
    exact (ShuffleSum.fixed k t f bs (input (stripe 6 12 b) a) h hb q (by decide)
      (enough q a b ha hl (by omega) hh)
      (transfer _ a ha (from_check (by decide) b hm))).trans near
  have hg : 3 ≤ b.val ∧ b.val ≤ 29 := by
    have hn : b.val ≠ 2 ∧ b.val ≠ 30 := by
      simpa [Fin.ext_iff] using hx
    omega
  rw [times,ite_eq_right hx] at hh
  exact (ShuffleSum.fixed k t f bs (input (stripe 15 4 b) a) h hb q (by decide)
    (enough q a b ha hl hc hh)
    (transfer _ a ha (from_check (by decide) b (range b hg.1 hg.2)))).trans far
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
