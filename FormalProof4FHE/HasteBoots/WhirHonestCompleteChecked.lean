module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteDirect

@[expose] public section
/-! Compose the honest packet with the checked collector and prelude, charging both phases. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteChecked
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestDecoderPublic (Plan TripleFor parse)
open WhirHonestDecoderClaim (claim)
open WhirHonestCompleteBinding (Space Envelope attachHeader compiled)
open WhirHonestCompletePacket (aux parent proof ready produced selected decoded verified)
open WhirHonestHeader (Header)
open WhirHonestStreamProfile (profile)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Early)
open WhirHonestCompleteLimit (limit)
open WhirHonestParentChecked (initial accepted)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestCompleteResponse (budget)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirForkVerifier (Wire)
open WhirHonestCompleteDirect (bits failure)
open WhirOtp (Memory)
open WhirGoldFour (K)
noncomputable section

variable (p : Plan) (t : TripleFor p) (s : Space p t) (e : Envelope p t)
  (h : Header) (l : Layout) (a b d : Memory) (v : ℕ → K)

  (send : World → Wire p.base.k → Request)

structure Prefix (w : World) (f : Wire p.base.k) : Prop where
  same : claim p.params t = (send w f).table.design.claim
  start : value (initial (profile p.base) p.base.fuel (send w f)) w =
    some (parent p t s e h l a b d w,f)
  room : cost (initial (profile p.base) p.base.fuel (send w f)) w +
    budget p.base.fuel p.base.k ≤ cap

def passes (w : World) :=
  ∃ f, proof p t s e h l a b d v w = some f ∧
    accepted (profile p.base) (parse p) p.base.fuel (send w f) w

theorem submit (w : World) (ok : produced p t s e h l a b d v w)
    (pre : ∀ f, proof p t s e h l a b d v w = some f → Prefix p t s e h l a b d send w f) :
    passes p t s e h l a b d v send w := by
  let _ := p.base.nz
  obtain ⟨f,o,gen,yes,le⟩ := verified p t s e h l a b d v w ok
  have z := pre f gen
  exact ⟨f,gen,WhirHonestCompleteCap.checked (profile p.base) (parse p) p.base.fuel (send w f)
    w _ f o (selected p t s e h l a b d w) z.start (decoded p t s e h l a b d w) z.same yes
    ((Nat.add_le_add_left le _).trans z.room)⟩

theorem completeness (early : Early l) (fuel : 9 ≤ p.base.fuel)
    (small : limit l p.base (bits p) ≤ 2^47)
    (valid : ∀ w, ready p t s e h l a b d w)
    (pre : ∀ w f, proof p t s e h l a b d v w = some f → Prefix p t s e h l a b d send w f) :
    law {w | ¬ passes p t s e h l a b d v send w} ≤ 1 / 2^128 := by
  refine (measure_mono ?_).trans (failure p t s e h l a b d v early fuel small)
  intro w no
  exact ⟨valid w,fun ok => no (submit p t s e h l a b d v send w ok (pre w))⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteChecked
