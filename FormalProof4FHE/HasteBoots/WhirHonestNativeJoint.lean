module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFilled

@[expose] public section
/-! One successful sample suffices for every subsequently chosen header
and body. In particular these choices may depend on the shared history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeJoint
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativeDispatch (fill stable)
open WhirHonestNativeReady (readyAt sampledReady)
open WhirHonestNativeFilled (reuse)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompleteIssue (job Static)
open WhirHonestQueryInputs (fixed)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirPbsRows (Ciphertext)
noncomputable section

variable (r : Request) (ok : r.table.ready = true) (w : World)

def prepared := sampled r ok w ∧ readyAt r.advice.aux r.layout (fixed (base r ok)) w (job r ok w)

theorem after (pre : Static r ok) (hit : sampled r ok w) (h : Header) (g : Wire r.table.design.c.k) :
    prepared (fill r h g) ok w := by
  have a := reuse w r ok h g pre.first hit
  exact ⟨a,sampledReady w (fill r h g) ok (stable r ok h g pre) a⟩

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
local notation "R" => setup t x y v
local notation "okV" => ready t x y v

theorem bound :
    law {z | ¬ ∀ (h : Header) (g : Wire v.c.k), prepared (fill R h g) okV z} ≤ 1 / 2^128 := by
  refine (measure_mono ?_).trans (WhirHonestNativeRun.preprocessing t x y v)
  intro z bad hit
  exact bad (after R okV z (settings t x y v) hit)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeJoint
