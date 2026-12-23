module
public import FormalProof4FHE.TFHE.PBSMixedCountPaths
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

variable (L R : List C) (z : Pos)

theorem swap (a b : C) :
    paths (a::b::L) z = paths (b::a::L) z := by
  simp only [paths]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [sub_right_comm]

theorem perm {L R : List C} (h : L.Perm R) : paths L z = paths R z := by
  induction h generalizing z with
  | nil => rfl
  | cons a _ ih =>
    rw [paths,paths]
    exact Finset.sum_congr rfl fun i _ => ih _
  | swap a b l => exact swap _ _ _ _
  | trans _ _ ih hj => exact (ih _).trans (hj _)

theorem exchange : paths (L++R) z = paths (R++L) z :=
  perm z List.perm_append_comm

def opposite (L : List C) := L.map fun a => -a

theorem reverse_sign : paths (opposite L) (-z) = paths L z := by
  induction L generalizing z with
  | nil => simp [opposite,paths]
  | cons a L ih =>
    rw [show opposite (a::L) = -a :: opposite L from rfl,paths,paths]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flip,show -z - -mark a i = -(z - mark a i) by abel,ih]

theorem sum_left (a : C) :
    paths (L++a::R) z = ∑ i, paths (L++R) (z-mark a i) := by
  rw [exchange, List.cons_append,paths]
  exact Finset.sum_congr rfl fun _ _ => exchange _ _ _
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
