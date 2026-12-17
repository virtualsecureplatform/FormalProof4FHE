module
public import FormalProof4FHE.HasteBoots.WhirHonestJointReplay
public import FormalProof4FHE.HasteBoots.WhirHonestJointRouting

@[expose] public section
/-! Adaptive public PBS soundness on paths with no prior scalar challenge read. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointPublic
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamProfile (Profile profile size)
open WhirHonestStreamRouting (failure)
open WhirHonestStreamSplitRequest (check forged)
open WhirHonestStreamEightyGame (verify)
open WhirHonestStreamEightyPublic (binding)
open WhirHonestStreamContactBase (canonical)
open WhirHonestJointReplay (untouched)
open WhirHonestStreamSplitProgram (freeze)
open WhirHonestScalarScope (Clear)
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request) (r : Profile)

theorem transfer (w : World) (bad : w ∈ forged p route) : failure p route w := by
  obtain ⟨no,h⟩ := bad
  rw [result,Function.comp_apply] at h
  obtain ⟨u,hit⟩ := Option.ne_none_iff_exists'.mp h
  let a := route (value p w)
  have yes : value (audit a) w = some u := by
    unfold check verify at hit
    split at hit
    · exact hit
    · cases hit
  apply WhirHonestStreamDesign.output a w
  refine ⟨u,yes,?_⟩
  unfold WhirHonestSelectedVerifier.incorrect
  rw [binding a w u yes]
  exact fun eq => no ⟨eq,canonical _ eq⟩

theorem sound :
    law {w | cost p w ≤ 2^46 ∧ profile (route (value p w)).table.design.c = r ∧
      untouched r.d p w ∧ w ∈ forged p route} ≤ 7 / 2^83 := by
  let ref : World := fun _ => 0
  let q := freeze (Clear r.d) ref p
  refine (measure_mono ?_).trans ((WhirHonestJointRouting.priced q route r (2^46)
    WhirHonestJointPrice.bound (by decide) (by decide) (WhirHonestJointReplay.fresh _ _ _)).trans
      (WhirHonestJointPrice.full _ _ _ (size r.n)))
  rintro w ⟨small,eq,ok,hit⟩
  obtain ⟨same,le⟩ := WhirHonestJointReplay.preserve r.d ref p w ok
  change value q w = value p w at same
  refine ⟨le.trans small,?_,?_⟩
  · rw [same,eq]
  · unfold WhirHonestStreamRouting.failure
    rw [same]
    exact transfer p route w hit

end
end FormalProof4FHE.HasteBoots.WhirHonestJointPublic
