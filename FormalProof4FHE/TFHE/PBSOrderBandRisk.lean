module
public import FormalProof4FHE.TFHE.PBSOrderBandEscape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderBand
open Double Triple.Dormant Transcript Harmonic
open TwoWeights (tuned)
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse

def prepaid := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (stop (C u))

theorem tape (hn : G ≤ 5517) (hg : 5325 ≤ G)
    (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    prepaid rows bits t os ≤ 230/2^40 + 1/2^45 + 1/2^534 + 1/2^73 + 10/2^56 := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    both a.1 t (Hybrid.input bits a) L (by simpa) (by simpa) (by simpa)
      (fun o h => hb o (List.mem_reverse.mp h)))
  rw [Hybrid.mean_add,Logged.normalized] at hh
  have he := Sparse.fixed (n:=n) rows
    (fun s R r => flag (¬Greedy.cool (secret s) t r R)) (fun s r => Greedy.bad (secret s) t r)
  exact hh.trans ((add_le_add he le_rfl).trans (by norm_num))

def risk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (remains (C u))

theorem charge {v : ℕ} (cs : Fin v → Cipher) (hn : v ≤ 5517) (h : TwoWeights.heavy tuned cs) :
    (stop cs ∨ Sparse.small cs 72) ∨ remains cs := by
  by_cases he : stop cs
  · exact .inl (.inl he)
  rcases LevelSix.charge cs hn h with (hh|hh)|hh
  · exact False.elim (he (.inl hh))
  · exact .inl (.inr hh)
  exact .inr ⟨he,hh⟩

theorem account (hn : G ≤ 5517) :
    TwoWeights.risk tuned rows bits t os ≤
      prepaid rows bits t os + Sparse.risk rows bits t os 72 + risk rows bits t os := by
  unfold TwoWeights.risk prepaid Sparse.risk risk
  rw [←Hybrid.mean_add,←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [←Finset.expect_add_distrib,←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ => (flag_union (charge _ (by simpa))).trans
    (add_le_add (flag_union id) le_rfl)
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
