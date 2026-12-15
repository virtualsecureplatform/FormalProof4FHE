module
public import FormalProof4FHE.HasteBoots.WhirHonestWorldReader

@[expose] public section
/-! Both stage readers agree with the combined observation tape.
The branch histories need only be sublists of that tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderPair
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan Output sample Linked payload_runs)
open WhirHonestPackageFields (Readers exact_log)
open WhirHonestWorldReader (Configured resized reads)
open WhirHonestLoop (Run)
open WhirRootRegistration (packets)
open WhirAuxFork (Parent)
open WhirForkExecution (Passed Check)
noncomputable section

variable (u : Fixed) (w : World) (x : InputPlan u)

structure Setup : Prop where
  br : Configured u.base.l u.base.d u.base.fuel w
  ks : Configured u.base.z u.base.d u.base.fuel w

private theorem contained {A : Type} {p : Check A} {a : A} {ls obs : List Observation}
    (run : Run w p a ls) (sub : ls.Sublist obs) : Passed w obs p a := by
  unfold Run at run
  rw [Passed,run]
  exact ⟨rfl,sub⟩

variable {obs : List Observation}

theorem readers (ok : Setup u w) {pkg : Output u} (run : Run w (sample u x) pkg obs) :
    Readers u.base.d u.base.fuel pkg obs := by
  have agree := WhirHonestPackageSampler.truthful u.base.d u.base.fuel u.aux x run
  obtain ⟨br,ks⟩ := payload_runs u x run
  have eq := exact_log u.base.d u.base.fuel u.aux x run
  rw [eq] at agree ⊢
  exact ⟨reads _ _ _ w (resized _ _ _ _ pkg.leftWidth ok.br)
      (contained w br (List.sublist_append_left _ _)) agree,
    reads _ _ _ w (resized _ _ _ _ pkg.rightWidth ok.ks)
      (contained w ks (List.sublist_append_right _ _)) agree⟩

theorem linked (ok : Setup u w) {p : Parent}
    (run : Run w (sample u x) (packets u.base.reg p) obs) :
    Linked u x p w := by
  unfold Linked
  rw [show WhirPreludeTrace.events w (sample u x) = obs from congrArg Prod.snd run]
  exact readers u w x ok run

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderPair
