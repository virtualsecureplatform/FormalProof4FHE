module
public import FormalProof4FHE.TFHE.PBSOctSumFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OctSum
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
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

theorem union (hb : ∀ o ∈ bs, o = op) (A : Finset (Tuple bs.length))
    (ha : ∀ q ∈ A, repeated q) :
    (𝔼 u, flag (Letters.event (issued t k f bs u) A)) ≤
      flag (¬Letters.valid k t) + A.card * (1/2^11250) := by
  by_cases h : Letters.valid k t
  · rw [flag_false (not_not.mpr h),zero_add]
    let P := fun q : ↥A => fun u =>
      q.val ∈ Harmonic.residual (requests (issued t k f bs u))
    have hh := Four.sum_bound P (fun q => fixed k t f bs h hb q.val (ha _ q.property))
    rw [Fintype.card_coe] at hh
    refine le_trans ?_ hh
    exact Finset.expect_le_expect fun u _ => monoFlag fun ⟨q,hq,hh⟩ => ⟨⟨q,hq⟩,hh⟩
  rw [flag_true h]
  refine Finset.expect_le Finset.univ_nonempty fun _ _ =>
    le_trans (b := 1) ?_ (le_add_of_nonneg_right (by positivity))
  unfold flag
  split <;> norm_num


variable (rows : RowLaws stock) (bits : Fin (n+1) → Bool)

theorem all (hb : ∀ o ∈ bs, o = op) (A : Finset (Tuple bs.length))
    (ha : ∀ q ∈ A, repeated q) :
    Letters.chance t bs rows bits A ≤ 1/2^69 + A.card * (1/2^11250) := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    union a.1 t (Hybrid.input bits a) bs hb A ha)
  rw [Hybrid.mean_add,Logged.normalized] at hh
  exact hh.trans (add_le_add (Letters.rare t rows n) le_rfl)
end Circuit.OctSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
