module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePacket

@[expose] public section
/-! Bound rejection of an honest direct submission, including prover failure and exhaustion of the verifier cap. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteDirect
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
open WhirHonestParentSubmission (accept)
open WhirOtp (Memory)
open WhirGoldFour (K)
noncomputable section

variable (p : Plan) (t : TripleFor p) (s : Space p t) (e : Envelope p t)
  (h : Header) (l : Layout) (a b d : Memory) (v : ℕ → K)

def passes (w : World) :=
  ∃ f, proof p t s e h l a b d v w = some f ∧
    accept (profile p.base) (parse p) p.base.fuel
      (claim p.params t,parent p t s e h l a b d w,f) w

def bits := if p.base.pow18 then 18 else 17

theorem difficulty : bits p = 17 ∨ bits p = 18 := by
  unfold bits
  split <;> simp

theorem failure (early : Early l) (fuel : 9 ≤ p.base.fuel)
    (small : limit l p.base (bits p) ≤ 2^47) :
    law {w | ready p t s e h l a b d w ∧ ¬ produced p t s e h l a b d v w} ≤ 1 / 2^128 :=
  (WhirHonestCompleteMine.failure (aux p) l (compiled p t s) (attachHeader p t e h) a b d v
    early (difficulty p) (Nat.lt_of_lt_of_le (by decide : 0 < 9) fuel)).trans
    (WhirHonestCompleteLimit.numeric _ _ _ fuel small)

theorem submit (small : WhirHonestCompleteResponse.budget p.base.fuel p.base.k ≤ 2^46)
    (w : World) (ok : produced p t s e h l a b d v w) : passes p t s e h l a b d v w := by
  let _ := p.base.nz
  obtain ⟨f,o,gen,yes,le⟩ := verified p t s e h l a b d v w ok
  exact ⟨f,gen,WhirHonestCompleteCap.direct (profile p.base) (parse p) p.base.fuel w _ f o
    (selected p t s e h l a b d w) (decoded p t s e h l a b d w) yes (le.trans small)⟩

theorem completeness (early : Early l) (fuel : 9 ≤ p.base.fuel)
    (small : limit l p.base (bits p) ≤ 2^45)
    (valid : ∀ w, ready p t s e h l a b d w) :
    law {w | ¬ passes p t s e h l a b d v w} ≤ 1 / 2^128 := by
  have fits := (WhirHonestCompleteLimit.verifier l p.base (bits p)).trans small
  refine (measure_mono ?_).trans (failure p t s e h l a b d v early fuel (small.trans (by decide)))
  intro w no
  exact ⟨valid w,fun ok => no (submit p t s e h l a b d v (fits.trans (by decide)) w ok)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteDirect
