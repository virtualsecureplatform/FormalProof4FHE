module
public import FormalProof4FHE.TFHE.PBSMixedPhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame Key representative)
variable (t : Twiddles) (z : Frame) (k : Key) (i : Bool) (d l : ℕ)
theorem previous (hd : 42 ≤ d) (hl : 42 ≤ l)
    (hg : ¬Spectral.heavy (secret k.1) k.2.1)
    (h : band i d l (secret k.1) (Merge.result t k z)) :
    Spectral.extreme (secret k.1) t (representative z.2) z.1 l k.2.1 k.2.2.2 := by
  let s := secret k.1
  let v := representative z.2
  let q := pilot s v
  let c := center s v z.1
  let R := k.2.1
  intro x hx hr hb
  apply le_of_not_gt
  intro hn
  rw [← hr] at hn hb
  rw [show reference s v z.1 (keyErrors (raw x)) t =
    Coupled.attempt q t c positive (keyErrors (raw x)) from rfl,
    ← sum_eq q t R c x hx,Interior.score_eq q t R c x hx] at hn
  have hv : |∑ i, (((replay q t R c).noise.rotation x).backend i:ℝ)| ≤ Spectral.cap q := by
    change Spectral.within (Coupled.attempt q t c positive (keyErrors (raw x))) R at hb
    unfold Spectral.within Coupled.attempt at hb
    rw [raw_eq x hx] at hb
    exact Spectral.sum q t R (words x) c positive hg hb
  obtain ⟨j,hj⟩ := near_bit (withRing q R) l ((replay q t R c).toLookup admissible)
    admissible x hv hn
  rw [←word_eq q t R c x hx,hr] at hj
  have hp : readPhase q (Merge.result t k z) = readPhase s (Merge.result t k z) := by
    unfold Merge.result
    rw [read_extract,read_extract]
    rfl
  change Within (readPhase q (Merge.result t k z)).val _ _ at hj
  rw [hp] at hj
  exact Interior.fixed i d l hd hl s (Merge.result t k z) h j hj
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
