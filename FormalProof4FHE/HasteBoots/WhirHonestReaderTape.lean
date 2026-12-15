module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderRisk
public import FormalProof4FHE.HasteBoots.WhirPreludeReplay

@[expose] public section
/-! Reconstruct the readers from the observations of the seed sampler.
Both reconfigured branches return the same messages on the reconstructed
tape and on the live oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderTape
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan sample)
open WhirHonestReaderFixed (fixed recipe readers)
open WhirHonestReaderBranch (stage message)
open WhirHonestStageRegistry (Ready entry payloads exact_entry)
open WhirHonestStagePair (both)
open WhirHonestStageSampler (Plan generate exact_run)
open WhirHonestLoop (Run)
open WhirStageReader (Spec Message resize)
open WhirHonestSeedReader (frames)
open WhirSharedMachine (shared)
open WhirPreludeTrace (events)
open WhirPreludeCases (tape)
open WhirGroundQueries (answer)
noncomputable section

private theorem branch (pr : Digest) (fuel : ℕ) (t w : World)
    {p q r : ℕ} (cfg : Spec p r) (h : p = q) (a : WhirOtp.Memory)
    (x : Plan (resize cfg h)) (m : Message (resize cfg h)) (obs : List Observation)
    (ok : Run w (generate _ pr fuel a x) m obs) :
    Run w (generate _ pr fuel a (stage pr fuel t cfg h x)) (message pr fuel t cfg h m) obs := by
  subst q
  obtain ⟨eq,run⟩ := (exact_run _ pr fuel a x).mp ok
  apply (exact_run _ pr fuel a _).mpr
  exact ⟨congrArg (message pr fuel t cfg rfl) eq,run⟩

variable (u : Fixed) (x : InputPlan u) (w : World)

def recorded := tape (events w (sample u x))

private theorem transport (t : World) (out : WhirHonestPackageSampler.Pair x)
    (obs : List Observation)
    (ok : Run w (both u.base.d u.base.fuel u.aux x.br x.ks) out obs) :
    let y := recipe t u x
    Run w (both u.base.d u.base.fuel u.aux y.br y.ks)
      (message u.base.d u.base.fuel t u.base.l _ out.1,
       message u.base.d u.base.fuel t u.base.z _ out.2) obs := by
  obtain ⟨ls,rs,bl,dr,eq⟩ := (WhirHonestStagePair.split _ _ _ _ _).mp ok
  intro y
  exact (WhirHonestStagePair.split _ _ _ _ _).mpr
    ⟨ls,rs,branch _ _ t w u.base.l _ _ x.br _ _ bl,branch _ _ t w u.base.z _ _ x.ks _ _ dr,eq⟩

theorem messages (ready : Ready u.base.d u.base.fuel u.aux w x) :
    let t := recorded u x w
    let y := recipe t u x
    Ready u.base.d u.base.fuel u.aux t y ∧
      payloads u.base.d u.base.fuel u.aux w y = payloads u.base.d u.base.fuel u.aux t y := by
  intro t y
  obtain ⟨obs,run⟩ := (exact_entry _ _ _ _ x).mpr ready
  have replay : Run t (sample u x) (entry u.base.d u.base.fuel u.aux w x) obs := by
    have truth := (OracleProgram.run_replay (sample u x)).truthful (shared w)
    exact ((OracleProgram.run_replay (sample u x)).replay _ _
      (WhirPreludeCases.truthful truth)).trans run
  obtain ⟨out,live,_⟩ := (WhirHonestPackageSampler.exact_run _ _ _ x).mp run
  have copy : Run t (both u.base.d u.base.fuel u.aux x.br x.ks) out obs := by
    let prog := both u.base.d u.base.fuel u.aux x.br x.ks
    have truth := (OracleProgram.run_replay prog).truthful (shared w)
    have log : events w prog = obs := congrArg Prod.snd live
    have eq : events w (sample u x) = obs := congrArg Prod.snd run
    unfold Run t recorded
    rw [eq,← log]
    exact ((OracleProgram.run_replay prog).replay _ _ (WhirPreludeCases.truthful truth)).trans (by rw [log]; exact live)
  have l := transport u x w t out obs live
  have r := transport u x t t out obs copy
  refine ⟨(WhirHonestReaderFixed.ready t u x).mpr ((exact_entry _ _ _ _ x).mp ?_),?_⟩
  · exact ⟨obs,by rw [WhirHonestStageRegistry.sampled _ _ _ _ _ replay]; exact replay⟩
  · have eq : answer (both u.base.d u.base.fuel u.aux y.br y.ks) w =
        answer (both u.base.d u.base.fuel u.aux y.br y.ks) t :=
      congrArg Prod.fst (l.trans r.symm)
    unfold payloads
    rw [eq]

theorem agree (ready : Ready u.base.d u.base.fuel u.aux w x) :
    let t := recorded u x w
    frames (fixed t u) w (recipe t u x) := by
  intro t
  obtain ⟨ok,eq⟩ := messages u x w ready
  have hit := WhirHonestSeedRisk.configured (fixed t u) t (recipe t u x) (readers t u) ok
  change frames (fixed t u) w (recipe (recorded u x w) u x)
  unfold frames
  erw [eq]
  exact hit

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderTape
