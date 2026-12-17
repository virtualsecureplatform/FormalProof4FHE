module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelect

@[expose] public section
/-! Installing mask readers preserves stage readiness for each branch output. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReady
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

theorem raw (rs : Roots) : attempt R ok rs = attempt Q yes rs := by
  have h := retained d e l r first second bs f g
  change WhirHonestProducerPair.generate c.profile 9 1 a newPlan c.fields rs
    (plan d e).left (plan d e).right =
    WhirHonestProducerPair.generate c.profile 9 1 a old c.fields rs
    (plan d e).left (plan d e).right
  unfold WhirHonestProducerPair.generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  simp only [h.1,h.2.1,h.2.2]
  rfl

open WhirHonestStageRegistry (Ready)
open WhirHonestRetarget (Positions recipe)
open WhirGkrLayout (Chain)

variable (w : World)
set_option maxHeartbeats 650000 in
theorem retarget (i : Chain (br b) equations gates) (j : Chain (ks z) equations gates)
    (p : Positions old i j) :
    Ready c.profile 9 a w (recipe newPlan i j ⟨p.leftPos,p.rightPos⟩) =
      Ready c.profile 9 a w (recipe old i j p) := by
  unfold Ready WhirHonestStageFailure.Failure WhirHonestStageSampler.rhs
  rfl

set_option maxHeartbeats 650000 in
theorem built (rs : Roots) (o : Option (Pair (br b) (ks z) equations gates)) :
    prepared R ok w (select R ok rs o) = prepared Q yes w (select Q yes rs o) := by
  have eq := retarget c d e l r a first second bs f g w
  have fallback := eq (plan d e).left (plan d e).right ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  cases o with
  | none => exact fallback
  | some out =>
    unfold select WhirHonestQuerySchedule.build
    dsimp only
    split
    · rename_i p
      split
      · exact eq out.1.1 out.2.1 ⟨p.leftPos,p.rightPos⟩
      · rename_i h
        exact (h ⟨p.leftPos,p.rightPos⟩).elim
    · rename_i h
      split
      · rename_i p
        exact (h ⟨p.leftPos,p.rightPos⟩).elim
      · exact fallback
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReady
