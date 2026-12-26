module
public import FormalProof4FHE.TFHE.PBSLettersOct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Letters
open Double Triple.Dormant Transcript
open scoped Classical
open Pivot (Site)
open PhaseSum (fibres displacement preimage)
open Five (Oct)
set_option exponentiation.threshold 18000

theorem reduce (k u v : Z) (hk : ¬Quarter.low k) (h : k*u = k*v) :
    Five.reduce u = Five.reduce v := by
  by_contra hn
  obtain ⟨w,hw⟩ := Five.solve_four (u-v) (by rwa [map_sub,sub_ne_zero])
  apply hk
  change k+k+(k+k) = 0
  calc
    _ = 4*k := by ring
    _ = 0 := by rw [←hw,mul_assoc,mul_comm (u-v),mul_sub,h,sub_self,mul_zero]

theorem compressed (k : Z) (hk : ¬Quarter.low k) (r : ℕ)
    (a b : Fin r → Alphabet)
    (h : displacement (letter k) r a = displacement (letter k) r b) :
    displacement oct r a = displacement oct r b := by
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  simp only [displacement,Prod.fst_sum,Prod.snd_sum,letter,←Finset.mul_sum] at hp hq
  apply Prod.ext
  · simp only [displacement,Prod.fst_sum,oct,←map_sum]
    exact reduce k _ _ hk hp
  simp only [displacement,Prod.snd_sum,oct,←map_sum]
  exact reduce k _ _ hk hq

theorem bound (k : Z) (hk : ¬Quarter.low k) :
    fibres (PhaseSum.parallel (ι := Site) (letter k)) 4 (28^2758) := by
  rw [←Priority.sites]
  exact PhaseSum.product _ _ _ (PhaseSum.compress _ _ _ 28 oct_bound (compressed k hk 4))
end Circuit.Letters
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
