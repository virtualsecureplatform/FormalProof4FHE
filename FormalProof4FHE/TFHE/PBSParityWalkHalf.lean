module
public import FormalProof4FHE.TFHE.PBSParityWalkLetter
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
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

open Letters (Alphabet raw letter)

theorem half (a b : Z) (h : HalfWave.half*a = HalfWave.half*b) : red a = red b := by
  have ht := Sparse.zero_mod (a-b) (by rw [mul_sub,h,sub_self])
  rwa [map_sub,sub_eq_zero] at ht

theorem compressed (r : ℕ)
    (a b : Fin r → Alphabet)
    (h : displacement (letter HalfWave.half) r a = displacement (letter HalfWave.half) r b) :
    displacement image r a = displacement image r b := by
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  simp only [displacement,Prod.fst_sum,Prod.snd_sum,letter,←Finset.mul_sum] at hp hq
  apply Prod.ext
  · simp only [displacement,Prod.fst_sum,image,←map_sum]
    exact half _ _ hp
  simp only [displacement,Prod.snd_sum,image,←map_sum]
  exact half _ _ hq

theorem bound :
    fibres (PhaseSum.parallel (ι := Site) (letter HalfWave.half)) 5 (272^2758) := by
  rw [←Priority.sites]
  exact PhaseSum.product _ _ _ (PhaseSum.compress _ _ _ 272 image_bound (compressed 5))
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
