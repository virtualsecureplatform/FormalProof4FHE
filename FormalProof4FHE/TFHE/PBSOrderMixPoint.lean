module
public import FormalProof4FHE.TFHE.PBSOrderMixSelect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Pivot (Site)
open Letters (places letter)
open PhaseSum (parallel)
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

theorem witness {r : ℕ} (L : List Z) (h : L.length = r) :
    ∃ V : Fin r → Z, List.ofFn V = L := by
  subst r
  exact ⟨L.get,List.ofFn_get L⟩

theorem number (d : ℕ) :
    PhaseSum.cost (1/2^5415) (Fintype.card Z) (5*d) ((272^d)^2758) ≤ 1/2^(4689*d) := by
  have hu := pow_le_pow_left₀ (by unfold PhaseSum.cost;positivity) ParityWalk.numeric d
  simp only [PhaseSum.cost,Nat.cast_pow] at hu ⊢
  rw [mul_pow,div_pow,one_pow] at hu
  rw [pow_mul _ 5,pow_mul _ 4689,pow_right_comm _ d 2758]
  exact hu

/-- Every selected order contributes 4,689 bits. Ten usable occurrences
suffice and the odd factors need not agree in either half. -/
theorem layers (h : OK) (hb : ∀ o ∈ bs, o = op) (q : Tuple bs.length)
    (I : Finset ℕ) (hf : full (List.ofFn q).tail I) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤
      1/2^(4689*I.card) := by
  by_cases he : I.card = 0
  · rw [he,mul_zero,pow_zero,div_one]
    exact Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag;split <;> norm_num
  obtain ⟨U,V,hu,hv,hp⟩ := select _ _ hf
  obtain ⟨A,rfl⟩ := witness _ hu.1
  obtain ⟨B,rfl⟩ := witness _ hv.1
  exact (fixed k t f bs A B h hb q (by omega) hp
    (bounded _ hu.2.2) (bounded _ hv.2.2)).trans (number I.card)
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
