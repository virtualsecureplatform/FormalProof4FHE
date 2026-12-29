module
public import FormalProof4FHE.HasteBoots.HayateVisible
public import FormalProof4FHE.HasteBoots.HayateDecoding
public import FormalProof4FHE.HasteBoots.HayatePublic

@[expose] public section
/-!
# PQ128 quantum replay with typed registration

The submission parser returns the data for one phase. This check has
no adversary-supplied exceptional sets, decoding-rate hypotheses or
assumptions of equality between those sets. It retains the requirement
that the typed data agree with the submitted proof at the reached
prefixes, including the received words used to form the lists.
-/
namespace FormalProof4FHE.HasteBoots.HayateBound

open HayateProfiles (Tape)
open HayateDecoding (Submission)
open HayateRolePrefix (Seen)
open HayateRole (Role)
open HayateExecution (bill stoppedEarly)
open HayatePartial (matchedAt)
open HayateCircuit (Reading Claim)
open HayateCertified (Certificate)
open HayateDispatch (Plan)
open HayateNative (Batch fusedRole prefixRole keyRole)
open HayateSecurity (Check Sound)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D P X Y P' X' Y' : Type} {W : QReg → Type}
    {k r d g j n r' d' g' j' n' h : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {m : Seen v} {s : Seen w}
    (p : Plan D W (bill v) (bill w))
    (a : Submission D W m) (b : Submission D W s)
    (left : Certificate main) (right : Certificate key)

def accepted : Check D W k := fun f l c =>
  stoppedEarly p f l ∨ ((∀ i, matchedAt p i f l) ∧
    a.checked p.encode p.first f l left c ∧ b.checked p.encode p.second f l right c)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)

theorem sound (base : Sound I adv ρ (HayateCertified.accepted p a.replay b.replay left right)) :
    Sound I adv ρ (accepted p a b left right) := by
  intro c
  refine (HayateReplay.success_mono I adv ρ _ _ ?_).trans (base c)
  rintro f l ⟨ok,bad⟩
  refine ⟨?_,bad⟩
  rcases ok with halt|⟨hdr,hm,hk⟩
  · exact Or.inl halt
  exact Or.inr ⟨hdr,a.complete _ _ _ _ _ _ hm,b.complete _ _ _ _ _ _ hk⟩

variable {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (prof : Protocol16BlowupProfile)
include hq hQ qt qt'

theorem protocol16 (u : Batch)
    (p : Plan D W (bill (fusedRole (g := g) u)) (bill (keyRole (g := h) u)))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.main16 (g := g) prof u))
    (sw : Submission D W (HayateVisible.switching (g := h) prof u)) :
    Sound I adv ρ (accepted p rot sw (HayatePublic.fused u) (HayatePublic.switching u)) :=
  sound p rot sw _ _ I adv ρ
    (HayatePublic.protocol16 I adv ρ hq hQ qt qt' u p unique rot.replay sw.replay)

theorem protocol17 (u : Batch)
    (p : Plan D W (bill (prefixRole (g := g) u)) (bill (keyRole (g := h) u)))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.main17 (g := g) prof u))
    (sw : Submission D W (HayateVisible.switching (g := h) prof u)) :
    Sound I adv ρ (accepted p rot sw (HayatePublic.prefixed u) (HayatePublic.switching u)) :=
  sound p rot sw _ _ I adv ρ
    (HayatePublic.protocol17 I adv ρ hq hQ qt qt' u p unique rot.replay sw.replay)

theorem one16
    (p : Plan D W (bill (HayateSingle.fused (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.single16 (g := g) prof))
    (sw : Submission D W (HayateVisible.singleKey (g := h) prof)) :
    Sound I adv ρ (accepted p rot sw HayatePublic.single16 HayatePublic.singleKey) :=
  sound p rot sw _ _ I adv ρ
    (HayatePublic.one16 I adv ρ hq hQ qt qt' p unique rot.replay sw.replay)

theorem one17
    (p : Plan D W (bill (HayateSingle.prefixed (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective p.encode)
    (rot : Submission D W (HayateVisible.single17 (g := g) prof))
    (sw : Submission D W (HayateVisible.singleKey (g := h) prof)) :
    Sound I adv ρ (accepted p rot sw HayatePublic.single17 HayatePublic.singleKey) :=
  sound p rot sw _ _ I adv ρ
    (HayatePublic.one17 I adv ρ hq hQ qt qt' p unique rot.replay sw.replay)

end
end FormalProof4FHE.HasteBoots.HayateBound
