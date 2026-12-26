module
public import FormalProof4FHE.TFHE.PBSArcFewer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (gain scale)
open Rotor (C point)
variable {n : ℕ}
set_option exponentiation.threshold 26000
open Letters (places)
open Rotor (rich times odd)
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)

def oddSet := Sparse.supp (fun j => 16*q j)

theorem odd_of_nonzero (b : C) (h : 16*point b ≠ 0) : odd b :=
  (by decide +kernel : ∀ v : C, 16*point v ≠ 0 → v.val % 2 = 1) b h

theorem not_low (b : C) (h : odd b) : ¬ Quarter.low (point b) := by
  unfold Quarter.low
  exact (by decide +kernel : ∀ v : C, v.val % 2 = 1 →
    point v + point v + (point v + point v) ≠ 0) b h

theorem active (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs)
    (hq : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid 5 q)
    (hu : ¬ Quarter.grid 4 q) : 1491 ≤ (oddSet q).card := by
  have hz : (fun j => 16*q j) ≠ (0 : Tuple n) := by
    intro he
    refine hu fun j => ?_
    have hx : 16*q j = 0 := congrFun he j
    rw [←reconstruct (q j) (hg j)] at hx ⊢
    exact (by decide +kernel : ∀ b : C, 16*point b = 0 → 2^(16-4) ∣ (point b).val) _ hx
  have hh := ParityWalk.separated cs q h 16 hq hz
  rwa [show ParityWalk.cutoff n = 1490 by simp [ParityWalk.cutoff,hn]] at hh
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
