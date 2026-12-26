module
public import FormalProof4FHE.TFHE.PBSMixedCountPair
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

theorem cross (A B U V : List C) :
    (A ++ B ++ (U ++ V)).Perm (A ++ U ++ (B ++ V)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc B U V).append_left A

def stretch : ℕ → List C → List C
  | 0, u => u
  | k+1, u => stretch k u ++ opposite (stretch k u)

theorem distribute (k : ℕ) :
    (stretch k (L++R)).Perm (stretch k L ++ stretch k R) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    simp only [stretch]
    apply List.Perm.trans (ih.append (ih.map (fun a => -a)))
    rw [List.map_append]
    exact cross _ _ _ _

theorem repeated (k : ℕ) (a : C) :
    (stretch (k+1) [a]).Perm (List.replicate (2^k) a ++ List.replicate (2^k) (-a)) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [stretch]
    apply List.Perm.trans (ih.append (ih.map (fun b => -b)))
    simp only [List.map_append,List.map_replicate,neg_neg,pow_succ,
      Nat.mul_two,List.replicate_add]
    exact (((List.perm_append_comm).append_left _).trans (cross _ _ _ _))
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
