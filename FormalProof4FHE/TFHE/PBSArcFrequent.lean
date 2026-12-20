module
public import FormalProof4FHE.TFHE.PBSArcOdd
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

theorem uniform (hg : Quarter.grid 5 q) (h : 1491 ≤ (oddSet q).card) :
    ∃ b : C, odd b ∧ 31 ≤ (places q (point b)).card := by
  let f : Fin n → C := fun i => Quarter.index 5 (q i)
  let B := fun u : C => (oddSet q).filter fun i => f i = u
  by_contra hn
  have hc (u : C) : (B u).card ≤ 30 := by
    have he (j) : j ∈ B u → q j = point u := fun hj =>
      (reconstruct _ (hg j)).symm.trans (congrArg point (Finset.mem_filter.mp hj).2)
    have hs : B u ⊆ places q (point u) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he j hj⟩
    rcases (B u).eq_empty_or_nonempty with hu|⟨i,hi⟩
    · simp [hu]
    have ha : 16*q i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rw [he i hi] at ha
    exact (Finset.card_le_card hs).trans (Nat.le_of_not_gt fun hv =>
      hn ⟨u,odd_of_nonzero _ ha,hv⟩)
  have he : (oddSet q).card = ∑ u, (B u).card := by
    have hh := Finset.sum_fiberwise (oddSet q) f (fun _ => (1:ℕ))
    simpa only [Finset.sum_const,smul_eq_mul,mul_one,B] using hh.symm
  have hh := he.trans_le (Finset.sum_le_sum fun u _ => hc u)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  omega

theorem relative (ha : odd a) (hg : Quarter.grid 5 q) :
    ∃ f : Fin n → C, ∀ j, q j = point (a * f j) := by
  obtain ⟨b,hb⟩ := Rotor.undo a ha
  refine ⟨fun j => b * Quarter.index 5 (q j),fun j => ?_⟩
  rw [←mul_assoc,hb,one_mul,reconstruct _ (hg j)]
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
