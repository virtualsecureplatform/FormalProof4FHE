module
public import FormalProof4FHE.TFHE.PBSOrderMixBound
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


open ShuffleSum (fibres tracks product)
variable {r M : ℕ} (V W : Fin r → Z)

theorem fixed (h : OK) (hb : ∀ o ∈ bs, o = op)
    (q : Tuple bs.length) (hr : 0 < r)
    (hl : (List.ofFn V ++ List.ofFn W).Subperm (List.ofFn q).tail)
    (hv : fibres (letter ∘ V) M) (hw : fibres (letter ∘ W) M) :
    (𝔼 u, flag (q ∈ Harmonic.residual (requests (issued t k f bs u)))) ≤
      PhaseSum.cost (1/2^5415) (Fintype.card Z) r (M^2758) := by
  cases bs with
  | nil =>
    have he := hl.length_le
    simp only [List.length_append,List.length_ofFn,List.length_tail,List.length_nil] at he
    omega
  | cons o bs =>
    obtain ⟨rfl,ht⟩ := List.forall_mem_cons.mp hb
    refine le_trans (b := 𝔼 u, flag (0 + Letters.total (issued t k f (op::bs) u) q = 0)) ?_ ?_
    · exact Finset.expect_le_expect fun u _ => monoFlag fun hi =>
        (zero_add _).trans (Letters.vanish _ _ hi)
    rw [Letters.law k t f bs ht,tracks (n:=bs.length)]
    rw [List.ofFn_succ,List.tail_cons] at hl
    exact bound (Letters.sample k t) (Letters.state k) Letters.encode
      (ParityWalk.regular k t h) (by positivity) (fun a => parallel (ι:=Site) (letter a))
      _ V W hl (ShuffleSum.product (ι:=Site) _ hv) (ShuffleSum.product (ι:=Site) _ hw) _ _ _
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
