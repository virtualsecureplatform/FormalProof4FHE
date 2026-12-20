module
public import FormalProof4FHE.TFHE.PBSParityWalkLift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse
local notation "H" => menu (List.length L) (cutoff (List.length L))

def openRisk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (¬lost (C u) ∧ RelationBands.heavy (C u))

theorem split : RelationBands.risk rows bits t os ≤
    risk rows bits t os + openRisk rows bits t os := by
  unfold RelationBands.risk risk openRisk
  rw [←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ =>
    flag_union fun h => or_iff_not_imp_left.mpr fun hn => ⟨hn,h⟩

theorem any_length (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 2^40) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      openRisk rows bits t (chain g) + g * (1/2^p) + (231/2^40 + 1/2^47) := by
  have hu := RelationBands.arbitrary rows bits t (chain g) d Hq
  rw [show (chain g).length = g by simp [chain]] at hu
  linarith only [hu,split rows bits t (chain g),chain_bound rows bits t g hg hn]
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
