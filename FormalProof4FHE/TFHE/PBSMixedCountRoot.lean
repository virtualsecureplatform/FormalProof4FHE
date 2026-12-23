module
public import FormalProof4FHE.TFHE.PBSMixedCountBlocks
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

def row (n : ℕ) (a : C) := List.replicate n a ++ List.replicate n (-a)

/-- The largest atom is bounded by a collision count with balanced
signs. The coefficients following the initial copies can all differ. -/
theorem mixed {M : ℕ} (r m : ℕ) (hl : L.length = 2^(m+1))
    (h : ∀ a ∈ L, paths (row r 1 ++ row (2^m) a) 0 ≤ M) :
    paths (List.replicate (2*r) 1 ++ L) z ≤ M := by
  let G := List.replicate r (1 : C)
  have hh (a) (ha : a ∈ L) : cost G (1+m) [a] ≤ M := by
    rw [cost,Nat.add_comm 1,perm 0 ((repeated m a).append_left _)]
    simpa only [G,opposite,List.map_replicate,row] using h a ha
  have he (U : List C) (hu : U.length = 2^m) (hm : ∀ a ∈ U, a ∈ L) :
      collision (G ++ U) ≤ M := by
    rw [show U = stretch 0 U from rfl,layer]
    exact reduce U G 1 m hu (fun a ha => hh a (hm a ha))
  rw [pow_succ] at hl
  rw [two_mul,List.replicate_add,←List.take_append_drop (2^m) L,perm z (cross _ _ _ _)]
  exact join _ _ _ (he _ (by rw [List.length_take];omega) (fun _ ha => List.mem_of_mem_take ha))
    (he _ (by rw [List.length_drop];omega) (fun _ ha => List.mem_of_mem_drop ha))

theorem double {M : ℕ} (r s : ℕ) (a : C)
    (h : paths (row r 1 ++ row s a) 0 ≤ M) :
    paths (List.replicate (2*r) 1 ++ List.replicate (2*s) a) z ≤ M := by
  have he : collision (List.replicate r 1 ++ List.replicate s a) ≤ M := by
    rw [collision,opposite,List.map_append,List.map_replicate,List.map_replicate,
      perm 0 (cross _ _ _ _)]
    exact h
  rw [two_mul,two_mul,List.replicate_add,List.replicate_add,perm z (cross _ _ _ _)]
  exact join _ _ _ he he
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
