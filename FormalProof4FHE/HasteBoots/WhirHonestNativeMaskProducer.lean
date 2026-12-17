module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRequest
public import FormalProof4FHE.HasteBoots.WhirHonestNativeInitial

@[expose] public section
/-! Keep the initial roots and checked branch producer unchanged when populating both sides. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProducer
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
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

theorem retained :
    WhirHonestPackageSampler.left newPlan = WhirHonestPackageSampler.left old ∧
    WhirHonestPackageSampler.right newPlan = WhirHonestPackageSampler.right old ∧
    (newPlan).flags = (old).flags := ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 800000 in
theorem roots :
    WhirHonestNativeRecord.start (setup t x y V) (ready t x y V) =
    WhirHonestNativeRecord.start (setup t x y U) (ready t x y U) := by
  unfold WhirHonestNativeRecord.start WhirHonestQueryPhases.initial WhirHonestRootSchedule.pick
  unfold WhirHonestRootSchedule.later WhirHonestTemplate.sources WhirHonestTemplate.template
  unfold WhirHonestRootSchedule.initial WhirHonestFixedSampling.bl WhirHonestFixedSampling.dr
  unfold WhirHonestCompiledFields.br WhirHonestCompiledFields.ks
    WhirHonestHistograms.br WhirHonestHistograms.ks WhirHonestRegistered.br WhirHonestRegistered.ks
  rfl

theorem same (rs : Roots) : guarded V rs = guarded U rs := by
  have h := retained d e l r first second bs f g
  change WhirHonestGuardedProducer.checked c.profile 9 1 a newPlan c.fields rs
    (plan d e).left (plan d e).right =
    WhirHonestGuardedProducer.checked c.profile 9 1 a old c.fields rs
    (plan d e).left (plan d e).right
  unfold WhirHonestGuardedProducer.checked WhirHonestProducerPair.generate
    WhirHonestProducerPair.br WhirHonestProducerPair.ks WhirHonestGuardedProducer.keep
    WhirHonestDenominatorPair.GoodPair
  simp only [h.1,h.2.1,h.2.2]
  rfl

theorem unchanged (w : World) :
    producer (setup t x y V) (ready t x y V) w = producer (setup t x y U) (ready t x y U) w := by
  rw [native,native,roots,same]
  rfl

theorem submitted (h : Header) (body : Wire 11) (w : World) :
    producer (send t x y c d e l r a first second bs f g left right h body)
      (admitted t x y c d e l r a first second bs f g left right h body) w =
    producer (setup t x y U) (ready t x y U) w :=
  (WhirHonestNativeDispatch.unchanged (setup t x y V) (ready t x y V) h body w
    (settings t x y V).first).trans (unchanged t x y c d e l r a first second bs f g left right w)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProducer
