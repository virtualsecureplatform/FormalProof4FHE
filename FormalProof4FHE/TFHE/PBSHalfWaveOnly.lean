module
public import FormalProof4FHE.TFHE.PBSHalfWaveSystem
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.HalfWave
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

theorem only (k : Tuple 13) :
    k ∈ Harmonic.residual (requests tape) ↔ k = all 13 := by
  rw [Harmonic.mem,equation,system]
  constructor
  · rintro ⟨hn,hk,ht⟩
    have hs (b : Fin 12) : k b.succ = -k 0 := eq_neg_of_add_eq_zero_right (hk b)
    have h₁ : k 1 = -k 0 := hs 0
    have h₂ : k 2 = -k 0 := hs 1
    rw [h₁,h₂,←neg_add,neg_eq_zero,order_two] at ht
    rcases ht with h|h
    · exfalso
      apply hn
      funext j
      exact Fin.cases h (fun b => by rw [hs,h,neg_zero]; rfl) j
    funext j
    refine Fin.cases h (fun b => ?_) j
    exact (hs b).trans ((congrArg Neg.neg h).trans (eq_neg_of_add_eq_zero_left double).symm)
  rintro rfl
  exact ⟨fun h => nonzero (congrFun h 0),fun _ => double,double⟩

theorem singleton : Harmonic.residual (requests tape) = {all 13} := by
  ext
  rw [only,Finset.mem_singleton]

theorem singular : ¬ Function.Surjective (requests tape) := by
  intro h
  have hm := (equation (all 13)).mpr ((system (all 13)).mpr ⟨fun _ => double,double⟩)
  refine nonzero (congrFun ((separates (all 13)).mp ?_) 0)
  intro v
  obtain ⟨d,rfl⟩ := h v
  rw [Harmonic.swap,hm]

theorem passes : Chord.ready tape 41 := by
  rw [Chord.ready,Chord.weight,singleton,Finset.sum_singleton,full.1]
  norm_num
end Circuit.HalfWave
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
