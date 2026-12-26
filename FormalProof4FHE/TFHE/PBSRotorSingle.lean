module
public import FormalProof4FHE.TFHE.PBSRotorFixed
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


theorem once (h : OK) (hb : ∀ o ∈ bs, o = op)
    (q : Tuple bs.length) (hq : OctSum.repeated q) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤ 1/2^11780 := by
  cases bs with
  | nil =>
    obtain ⟨a,_,hh⟩ := hq
    simp [places] at hh
  | cons o bs =>
    obtain ⟨rfl,ht⟩ := List.forall_mem_cons.mp hb
    obtain ⟨a,ha,hh⟩ := OctSum.enough (n := bs.length) q hq
    refine le_trans (b := 𝔼 u, flag (0 + Letters.total (issued t k f (op::bs) u) q = 0)) ?_ ?_
    · exact Finset.expect_le_expect fun u _ => monoFlag fun hi =>
        (zero_add _).trans (Letters.vanish _ _ hi)
    rw [Letters.law k t f bs ht]
    exact (PhaseSum.bound (Letters.sample k t) (Letters.state k) Letters.encode _
      (parallel (ι:=Site) (letter a)) 15 _ _ (ParityWalk.regular k t h)
      (by positivity) (OctSum.bound a ha) hh _ _).trans single

theorem batch (A : Finset (Tuple bs.length)) {b : ℝ}
    (ha : ∀ q ∈ A,
      (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤ b) :
    (𝔼 u, flag (Letters.event (issued t k f bs u) A)) ≤ A.card * b := by
  let P := fun q : ↥A => fun u =>
    q.val ∈ Harmonic.residual (requests (issued t k f bs u))
  have hh := Four.sum_bound P (fun q => ha _ q.property)
  rw [Fintype.card_coe] at hh
  refine le_trans ?_ hh
  exact Finset.expect_le_expect fun u _ => monoFlag fun ⟨q,hq,hh⟩ => ⟨⟨q,hq⟩,hh⟩
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
