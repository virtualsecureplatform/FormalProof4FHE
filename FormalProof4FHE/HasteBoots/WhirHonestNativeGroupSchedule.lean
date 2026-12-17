module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSide

@[expose] public section
/-! Mining reads combined symbols only. Replace world-dependent tree
descriptors by a fixed layout before pricing the adaptive transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSchedule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRows (Stored Polys)
open WhirHonestCompleteSchedule (mine first mid later last start)
open WhirHonestCompleteHead (raw nextState key)
open WhirHonestCompleteMain (edge)
open WhirHonestCompleteColumns (Data)
open WhirHonestStage (Result)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Readers)
open WhirGoldFour (K)
noncomputable section

variable {S R : Type} {q g p r m n : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ) (cfg : Spec p r) (msg : Message cfg)
    (d : Polys r) (G : Groups m r) (src : Data G) (H : Groups n r) (alt : Data H)

theorem same (h : Stored d G src) (k : Stored d H alt) (u : Result 1) :
    raw 0 ctx cfg msg G src u = raw 0 ctx cfg msg H alt u := by
  funext i j
  change WhirHonestCompleteRows.combine cfg msg G src (WhirVeilWire.block (key u) i) j =
    WhirHonestCompleteRows.combine cfg msg H alt (WhirVeilWire.block (key u) i) j
  simp only [WhirHonestCompleteRows.combine,h.mask,h.rows,k.mask,k.rows]

theorem equal (h : Stored d G src) (k : Stored d H alt) (a : ℕ → K) :
    mine pr grind base ctx fuel cfg msg G src a =
    mine pr grind base ctx fuel cfg msg H alt a := by
  have eq (u : Result 1) : start pr grind base ctx cfg msg G src u =
      start pr grind base ctx cfg msg H alt u := by
    unfold WhirHonestCompleteSchedule.start nextState
    rw [same ctx cfg msg d G src H alt h k]
  simp only [mine,mid,later,last,eq]
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSchedule
