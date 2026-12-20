module
public import FormalProof4FHE.TFHE.PBSMixedCountSwap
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

variable (G : List C) (k : ℕ)
def cost (G : List C) (k : ℕ) (L : List C) :=
  paths (G ++ opposite G ++ stretch k L) 0

theorem layer :
    collision (G ++ stretch k L) = cost G (k+1) L := by
  rw [collision,cost,stretch]
  apply perm
  simp only [opposite,List.map_append]
  exact cross _ _ _ _

theorem symmetric :
    cost (opposite G) k L = cost G k L := by
  have hh : opposite (opposite G) = G := by simp [opposite]
  rw [cost,cost,hh]
  exact perm 0 (List.perm_append_comm.append_right _)

theorem halves {M : ℕ} (hL : cost G (k+1) L ≤ M) (hR : cost G (k+1) R ≤ M) :
    cost G k (L++R) ≤ M := by
  have hu := (distribute L R k).append_left (G++opposite G)
  have he := hu.trans (cross _ _ _ _)
  rw [cost,perm 0 he]
  apply join
  · rwa [layer]
  rwa [layer,symmetric]

theorem reduce {M : ℕ} (m : ℕ) (hl : L.length = 2^m)
    (h : ∀ a ∈ L, cost G (k+m) [a] ≤ M) : cost G k L ≤ M := by
  induction m generalizing k L with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    exact h a (List.mem_singleton_self a)
  | succ m ih =>
    rw [pow_succ] at hl
    rw [←List.take_append_drop (2^m) L]
    apply halves
    · refine ih _ _ (by rw [List.length_take]; omega) ?_
      intro a ha
      rw [show k+1+m = k+(m+1) by omega]
      exact h a (List.mem_of_mem_take ha)
    refine ih _ _ (by rw [List.length_drop]; omega) ?_
    intro a ha
    rw [show k+1+m = k+(m+1) by omega]
    exact h a (List.mem_of_mem_drop ha)
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
