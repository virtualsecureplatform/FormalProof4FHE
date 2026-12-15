module
public import FormalProof4FHE.HasteBoots.WhirHonestProgress

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrProgress
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestProgress (Enough Productive request ret)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirHonestLoop (Frames draw)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestGkrSweep (sweep)
noncomputable section

variable {w : World} {log : List Observation} {pr : Digest} {fuel : ℕ}
    (positive : 0 < fuel) (enough : Enough pr fuel w log)
include positive enough

theorem series (tag : Input) (n : ℕ) (frames : Frames n) (pre : Input) :
    Productive w log (draw pr fuel tag n frames pre) := by
  induction n generalizing pre with
  | zero => exact ret _
  | succ n ih =>
    rw [draw]
    apply WhirHonestProgress.seq (request positive enough _ _)
    intro x _
    apply WhirHonestProgress.seq (ih _ _)
    exact fun _ _ => ret _

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem layer (j : Index s) (pre : Input) :
    Productive w log (WhirHonestGkrLayer.generate pr fuel c a x f j pre) := by
  unfold WhirHonestGkrLayer.generate
  apply WhirHonestProgress.seq (request positive enough _ _)
  intro alpha _
  apply WhirHonestProgress.seq (series positive enough _ _ _ _)
  intro t _
  apply WhirHonestProgress.seq (request positive enough _ _)
  exact fun _ _ => ret _

theorem layers (js : List (Index s)) (pre : Input) :
    Productive w log (sweep pr fuel a x f js c pre) := by
  induction js generalizing c pre with
  | nil => exact ret _
  | cons j js ih =>
    rw [sweep]
    apply WhirHonestProgress.seq (layer positive enough _ _ _ _ _ _)
    exact fun _ _ => ih _ _

theorem generate (pre : Input) :
    Productive w log (WhirHonestGkrSampler.generate pr fuel c a x f pre) := by
  unfold WhirHonestGkrSampler.generate
  apply WhirHonestProgress.seq (request positive enough _ _)
  intro first _
  apply WhirHonestProgress.seq (request positive enough _ _)
  exact fun _ _ => layers positive enough _ _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrProgress
