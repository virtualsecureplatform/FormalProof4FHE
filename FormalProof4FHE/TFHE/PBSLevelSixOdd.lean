module
public import FormalProof4FHE.TFHE.PBSLevelSixSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)

def oddSet := Sparse.supp (fun j => 32*q j)

theorem odd_of_nonzero (b : C) (h : 32*point b ≠ 0) : odd b :=
  (by decide +kernel : ∀ v : C, 32*point v ≠ 0 → v.val % 2 = 1) b h

theorem active (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs)
    (hq : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid 6 q)
    (hu : ¬ Quarter.grid 5 q) : 1491 ≤ (oddSet q).card := by
  have hz : (fun j => 32*q j) ≠ (0 : Tuple n) := by
    intro he
    refine hu fun j => ?_
    have hx : 32*q j = 0 := congrFun he j
    rw [←reconstruct (q j) (hg j)] at hx ⊢
    exact (by decide +kernel : ∀ b : C, 32*point b = 0 → 2^(16-5) ∣ (point b).val) _ hx
  have hh := ParityWalk.separated cs q h 32 hq hz
  rwa [show ParityWalk.cutoff n = 1490 by simp [ParityWalk.cutoff,hn]] at hh
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
