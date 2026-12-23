module
public import FormalProof4FHE.TFHE.PBSOrderMixPaths
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderMix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (WordPair Alphabet letter)
open ShuffleSum (preimage disp fibres)
variable (L U : List Z) (z : WordPair) (a : Z)

theorem block {M : ℕ} (h : ∀ b ∈ L, a*b=0) (hm : ∀ t, paths L t ≤ M) :
    paths (U ++ L) z ≤ paths (U.map (a*·)) (act a z) * M := by
  induction U generalizing z with
  | nil =>
    rw [List.nil_append,List.map_nil,paths]
    by_cases ht : act a z = 0
    · rw [ite_eq_left ht,one_mul]
      exact hm z
    rw [zero L z a h ht]
    exact Nat.zero_le _
  | cons b U ih =>
    rw [List.cons_append,List.map_cons,paths,paths,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [shift] using ih (z-letter b i)

theorem parity (z : WordPair) :
    paths (List.replicate 5 HalfWave.half) z ≤ 272 := by
  let V := fun _ : Fin 5 => HalfWave.half
  have he : List.ofFn V = List.replicate 5 HalfWave.half := by
    rw [List.ofFn_const]
  rw [←he,←counts]
  exact PhaseSum.compress (letter HalfWave.half) 5 ParityWalk.image 272
    ParityWalk.image_bound (ParityWalk.compressed 5) z

theorem step {M : ℕ} (h : ∀ b ∈ L, a*b=0) (hm : ∀ t, paths L t ≤ M)
    (hu : ∀ b ∈ U, a*b = HalfWave.half) (hs : U.length = 5) :
    paths (U ++ L) z ≤ 272*M := by
  have he : U.map (a*·) = List.replicate 5 HalfWave.half := by
    rw [←hs]
    exact List.eq_replicate_iff.mpr ⟨List.length_map _,fun b hb => by
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact hu _ hc⟩
  have hh := block L U z a h hm
  rw [he] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (parity _))
end Circuit.OrderMix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
