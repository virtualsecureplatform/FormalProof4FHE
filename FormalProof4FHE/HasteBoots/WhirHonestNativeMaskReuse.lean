module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJoint
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReady

@[expose] public section
/-! Reuse the original sample after installing the mask readers, payloads, header and proof body. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeMaskSelect (attempt prepared select selection sufficient)
open WhirHonestNativeMaskProducer (retained roots unchanged)
open WhirHonestCompleteCollect (chosen sampled)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestDenominatorPair (Pair)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMaskStage (Init put)
open WhirHonestNativeDispatch (fill)
open WhirHonestStreamProfile (profile)
open WhirTableInput (Side)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestNativeMaskRequest (configured send admitted)
open WhirHonestNativeInitial (guarded native)
open WhirHonestNativeRecord (start)
open WhirHonestCompleteCoverage (producer)
open WhirHonestFourRoots (Roots)
open WhirHonestNativeHeaders (updated)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (f g : Init) (left : Side 41) (right : Side 25)

local notation "V" => configured c d e l r a first second bs f g left right
local notation "U" => withHeads c d e l r a first second bs
local notation "old" => updated d e l r first second bs
local notation "newPlan" => updated d e (put l f) (put r g) first second bs

local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "Q" => setup t x y U
local notation "yes" => ready t x y U

open WhirHonestNativeMaskReady (raw built)
variable (w : World)

set_option maxHeartbeats 750000

theorem equivalent :
    prepared R ok w (chosen R ok w) = prepared Q yes w (chosen Q yes w) := by
  rw [selection,selection,roots,raw]
  exact built t x y c d e l r a first second bs f g left right w _ _

theorem populated (hit : sampled Q yes w) : sampled R ok w := by
  apply sufficient R ok w (settings t x y V).first
  · rw [unchanged]
    exact WhirHonestCompleteCoverage.branch Q yes w (settings t x y U).first hit
  · rw [equivalent]
    exact hit.ready

theorem submitted (h : Header) (body : Wire 11) (hit : sampled Q yes w) :
    WhirHonestNativeJoint.prepared (send t x y c d e l r a first second bs f g left right h body)
      (admitted t x y c d e l r a first second bs f g left right h body) w :=
  WhirHonestNativeJoint.after R ok w (settings t x y V)
    (populated t x y c d e l r a first second bs f g left right w hit) h body
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse
