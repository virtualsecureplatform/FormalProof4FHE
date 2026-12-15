module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedReader

@[expose] public section
/-! The sampler supplies the header used by the encoded reader.
Changing the codeword fields leaves all sampler queries unchanged. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedStage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Spec Message pre gpSize read)
open WhirHonestStageSampler (Plan generate)
open WhirHonestEncodedReader (Bank Uses Encoded spec)
open WhirHonestLoop (Run)
open WhirHonestDeepFields (Fits)
open WhirOtp (Memory)
noncomputable section

variable {p r : ℕ} (cfg : Spec p r) (bank : Bank r) (pr : Digest) (fuel : ℕ) (a : Memory)
    (s : Plan cfg) {w : World} {obs : List Observation} {msg : Message cfg}

def plan : Plan (spec cfg bank) := ⟨s.src,s.head,s.middle,s.suffix,s.size,s.width⟩

def adapt (m : Message cfg) : Message (spec cfg bank) :=
  ⟨m.head,m.values,m.cross,m.middle,m.suffix,m.out,m.rhs,m.headLen,m.midLen⟩

theorem unchanged :
    Run w (generate (spec cfg bank) pr fuel a (plan cfg bank s)) (adapt cfg bank msg) obs ↔
      Run w (generate cfg pr fuel a s) msg obs := by
  rw [WhirHonestStageSampler.exact_run,WhirHonestStageSampler.exact_run]
  constructor
  · rintro ⟨eq,run⟩
    let original : Message (spec cfg bank) → Message cfg := fun m =>
      ⟨m.head,m.values,m.cross,m.middle,m.suffix,m.out,m.rhs,m.headLen,m.midLen⟩
    exact ⟨congrArg original eq,run⟩
  · rintro ⟨eq,run⟩
    exact ⟨congrArg (adapt cfg bank) eq,run⟩

theorem header (run : Run w (generate cfg pr fuel a s) msg obs) :
    (pre cfg msg).take cfg.headBytes = s.head := by
  have eq := ((WhirHonestStageSampler.exact_run cfg pr fuel a s).mp run).1
  have head : msg.head = s.head := congrArg (fun m : Message cfg => m.head) eq
  obtain ⟨_,cut,_,_⟩ := WhirStageReader.frameCuts cfg msg
    ⟨fuel,WhirHonestStageSampler.passed cfg pr fuel a s run⟩
  have le : cfg.headBytes ≤ gpSize cfg := Nat.le_add_right _ _
  have part := congrArg (List.take cfg.headBytes) cut
  rw [List.take_take,min_eq_left le,← msg.headLen,List.take_left] at part
  rw [← msg.headLen,part,head]

theorem sampled (ok : Uses cfg bank) (run : Run w (generate cfg pr fuel a s) msg obs) :
    Encoded (bank s.head) (read cfg pr (pre cfg msg)) := by
  have h := WhirHonestEncodedReader.at_prefix cfg bank pr (pre cfg msg) ok
  rw [header cfg pr fuel a s run] at h
  exact h

theorem fits (ok : Uses cfg bank) (rows : (bank s.head).rows = s.src.v)
    (run : Run w (generate cfg pr fuel a s) msg obs) :
    Fits s.src.v (read cfg pr (pre cfg msg)) := by
  rw [← rows]
  exact WhirHonestEncodedReader.fits _ _ (sampled cfg bank pr fuel a s ok run)

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedStage
