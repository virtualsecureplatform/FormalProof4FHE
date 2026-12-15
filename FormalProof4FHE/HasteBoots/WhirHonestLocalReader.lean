module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderPair

@[expose] public section
/-! Test the two readers on the emitted frames alone. Successful
sampling makes these four scalar comparisons necessary and sufficient. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLocalReader
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan Output sample Linked payload_runs)
open WhirHonestPackageFields (Readers exact_log)
open WhirHonestStageReplay (Reads recovered)
open WhirHonestStageSampler (replay)
open WhirStageReader (Spec Message pre)
open WhirHonestLoop (Run)
open WhirRootRegistration (packets)
open WhirAuxFork (Parent)
open WhirForkExecution (Passed)
noncomputable section

def Matches {p r : ℕ} {cfg : Spec p r} (msg : Message cfg) :=
  cfg.gamma (pre cfg msg) = msg.out.gamma.2 ∧
  (cfg.base (pre cfg msg)).beta = msg.out.beta.2

variable (w : World) {obs : List Observation}

theorem frame {p r : ℕ} (cfg : Spec p r) (pr : NativeRootMessage.Digest) (fuel : ℕ)
    (msg : Message cfg) {ls : List Observation}
    (run : Run w (replay cfg pr fuel msg) msg.out ls) (sub : ls.Sublist obs)
    (agree : ObservationReplay.Agrees (WhirSharedMachine.shared w) obs) :
    Reads cfg pr fuel obs (pre cfg msg) ↔ Matches msg := by
  have passed : Passed w obs (replay cfg pr fuel msg) msg.out := by
    unfold Run at run
    rw [Passed,run]
    exact ⟨rfl,sub⟩
  obtain ⟨g,b⟩ := recovered cfg pr fuel obs passed agree
  exact ⟨fun h => ⟨h.first.trans g,h.second.trans b⟩,
    fun h => ⟨h.1.trans g.symm,h.2.trans b.symm⟩⟩

variable (u : Fixed) (x : InputPlan u)

def Pair (pkg : Output u) := Matches pkg.left.payload ∧ Matches pkg.right.payload

theorem readers {pkg : Output u} (run : Run w (sample u x) pkg obs) :
    Readers u.base.d u.base.fuel pkg obs ↔ Pair u pkg := by
  have agree := WhirHonestPackageSampler.truthful u.base.d u.base.fuel u.aux x run
  obtain ⟨br,ks⟩ := payload_runs u x run
  have eq := exact_log u.base.d u.base.fuel u.aux x run
  rw [eq] at agree ⊢
  exact and_congr (frame w _ _ _ _ br (List.sublist_append_left _ _) agree)
    (frame w _ _ _ _ ks (List.sublist_append_right _ _) agree)

theorem linked {p : Parent} (run : Run w (sample u x) (packets u.base.reg p) obs) :
    Linked u x p w ↔ Pair u (packets u.base.reg p) := by
  unfold Linked
  rw [show WhirPreludeTrace.events w (sample u x) = obs from congrArg Prod.snd run]
  exact readers w u x run

end
end FormalProof4FHE.HasteBoots.WhirHonestLocalReader
