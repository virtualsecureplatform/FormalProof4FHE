module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecGap

@[expose] public section
/-! A single almost sure event supplies every challenge read in
both schedules, including grouped point, coefficient and scalar draws. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Supply
open HayateGoldSix (K)
open InputIndexedOracle (World law)
open MeasureTheory
open Plan
variable {p q : Plan K} {r : Route p} {w : World} {f : Feed}



def supplies (f : Feed) {X : Type} [Fintype X] (c : Sampler Response X) :=
  ∀ d, ∃ x, f.get c.read d = some x

def stageReady (f : Feed) (c : Channel Response p) :=
  supplies f c.points ∧ supplies f c.ids ∧ ∀ ids, supplies f (c.coeff ids)

def ready (f : Feed) : {p : Plan K} → (r : Route p) → Channels Response r → Prop
  | _,.last _,c => stageReady f c
  | _,.step _ t,c => stageReady f c.1 ∧ ready f t c.2

def allReady (f : Feed) (src : Source Response r) :=
  supplies f src.coin ∧ supplies f src.head ∧ ready f r src.steps

theorem head {c : Channels Response r} (ok : ready f r c) :
    stageReady f (first (s := r) c) := by
  cases r with
  | last => exact ok
  | step => exact ok.1

variable (ok : Sampling.complete w)
include ok

theorem field {U : Type} [Fintype U] [Nonempty U]
    (room : 32 * (n*6) + 320 ≤ 31 * responseWords) (e : (Fin n → K) ≃ U) :
    supplies (Single.Xof.feed w) (fieldSampler room e) :=
  fun d => Sampling.draw_total ok d room e

theorem available (a : Setup) (i : Fin 6) :
    stageReady (Single.Xof.feed w) (channel liveRoots a i) := by
  refine ⟨field ok (room i).2.1 _,?_,?_⟩
  · intro d
    exact ⟨_,Feed.early _ (drawSampler_val _ _ _ (room i).1 (powers i).1
      (by have := (powers i).2; omega) _)⟩
  intro ids
  refine field ok ?_ _
  have few : (picks ids).card ≤ (stage i).draws := picks_card ids
  have := (room i).2.2
  change 32 * (((stage i).samples + (picks ids).card + 1) * 6) + 320 ≤ 31 * responseWords
  omega

theorem key (a : Setup) : allReady (Single.Xof.feed w) (switchSource liveRoots a) :=
  ⟨field ok (by decide) _,field ok (by simp only [plan]; decide +kernel) _,
    available ok a 0,available ok a 1⟩

theorem main (a : Setup) : allReady (Single.Xof.feed w) (rotateSource liveRoots a) :=
  ⟨field ok (by decide) _,field ok (by simp only [plan]; decide +kernel) _,
    available ok a 2,available ok a 3,
    available ok a 4,available ok a 5⟩

end Supply


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
