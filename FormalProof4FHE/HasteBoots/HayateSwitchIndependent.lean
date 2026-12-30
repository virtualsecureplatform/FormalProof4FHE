module
public import FormalProof4FHE.HasteBoots.HayateSwitchRejectMean
public import FormalProof4FHE.HasteBoots.HayateSwitchParameters

@[expose] public section
/-! An independent setup tape supplies the six matrices in order.
First split the accepted words by stage, then by projection row. Both
steps are bijections, so every joint test has the exact uniform law. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Parameters
open NativeFields (Goldilocks)
open TranscriptFrame (littleEndian_length)

open InputIndexedOracle (World law)
open MeasureTheory
open HayateAverage (mean)


def total := ∑ i, count i

theorem total_eq : total = 8495104 := by
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide +kernel

abbrev Words := Fin total → Goldilocks

def stageLayout : Words ≃ (∀ i, Fin (count i) → Goldilocks) :=
  (Equiv.arrowCongr (finSigmaFinEquiv (n := count)).symm (Equiv.refl Goldilocks)).trans
    (Equiv.piCurry fun _ _ => Goldilocks)

def assemble : Words ≃ Setup :=
  stageLayout.trans (Equiv.piCongrRight fun i => (layout i).symm)

theorem stage_order (v : Words) (i : Fin 6) :
    layout i (assemble v i) = fun j => v (finSigmaFinEquiv (n := count) ⟨i,j⟩) := by
  change layout i ((layout i).symm (stageLayout v i)) = _
  rw [Equiv.apply_symm_apply]
  rfl

def offset (i : Fin 6) := ∑ j : Fin i.val, count (Fin.castLE i.isLt.le j)

theorem row_order (v : Words) (i : Fin 6) (j : Fin (stage i).N)
    (l : Fin ((stage i).w-1)) :
    let pos := finSigmaFinEquiv (n := count) ⟨i,finProdFinEquiv (j,l)⟩
    assemble v i j l = v pos ∧
      pos.val = offset i + (j.val * ((stage i).w-1) + l.val) := by
  obtain ⟨h,r⟩ := row_major i (assemble v i) j l
  rw [stage_order] at h
  refine ⟨h.symm,?_⟩
  rw [finSigmaFinEquiv_apply]
  exact congrArg (offset i + ·) r

def generate (w : World) : Setup := assemble (Sampling.sample [] total w)

theorem finishes : ∀ᵐ w ∂law, ∃ f, Sampling.batch [] f w = some (assemble.symm (generate w)) := by
  unfold generate
  simp only [Equiv.symm_apply_apply]
  exact Sampling.returns [] _

theorem uniform (f : Setup → ℝ) :
    (∫ w, f (generate w) ∂law) = mean f := by
  refine (Sampling.average [] (fun v : Words => f (assemble v))).trans ?_
  exact (HayateRandomTape.reindex assemble.symm f).symm

end Parameters

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
