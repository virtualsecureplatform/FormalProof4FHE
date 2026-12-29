module
public import FormalProof4FHE.HasteBoots.HayatePackets

@[expose] public section
/-!
# The four interactive verifiers with typed prover messages

Each theorem combines the error estimate with the characterization
of complete annotated conversations. No parser is a parameter.
The characterization concerns the algebraic checks on a complete
conversation. Sampler interruption is already included in the
estimate independently of these checks.
-/
namespace FormalProof4FHE.HasteBoots.HayateAttached

open HayateKnowledge (History)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateInteractive (game)
open HayateCompiler (Estimate)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateAnnotations (erase verifier)
open HayateTyped (schema)
open HayatePackets (covers linked_covers result packet)
open HayateHalting (Fits batch single)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000

variable {M P X Y P' X' Y' : Type} {k r d g j n r' d' g' j' n' : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    (a : Claim k → History M → P) (b : Claim k → History M → P')
    (left : Certificate main) (right : Certificate key)
    (m : Seen v) (s : Seen w) (f : Format d r bs) (f' : Format d' r' bs')

def Checks :=
  Estimate (verifier _ (schema a b left right m s)) ∧
  ∀ (c : Claim k) (h : History M), h.length = (bill v ++ bill w).length →
    packet f (v (a c h)) (result a b left right c h).1 →
    packet f' (w (b c h)) (result a b left right c h).2 →
    ((∃ t, erase _ (schema a b left right m s) t = h ∧
      (verifier _ (schema a b left right m s)).complete c t) ↔ (game a b left right).complete c h)

theorem pair (hm : covers m f) (hs : covers s f')
    (limit : Fits (bill v)) (limit' : Fits (bill w)) : Checks a b left right m s f f' :=
  ⟨HayateAnnotations.estimate _ _ (HayateInteractive.recovers a b left right)
    (HayateInteractive.rounds a b left right limit limit'),
    fun c h => HayatePackets.accepts a b left right m s c h hm hs⟩

variable {h : ℕ} (prof : Protocol16BlowupProfile)

theorem protocol16 (u : Batch) (a : Claim u.gates → History M → Fused u g)
    (b : Claim u.gates → History M → Switching u h) :
    Checks a b (HayatePublic.fused u) (HayatePublic.switching u)
      (HayateVisible.main16 prof u) (HayateVisible.switching prof u)
      (HayateStagePrefix.main prof u.rows16) (HayateStagePrefix.key prof u.size) :=
  pair _ _ _ _ _ _ _ _ (linked_covers _ _ _ _ _) (linked_covers _ _ _ _ _)
    (batch u).1 (batch u).2.2

theorem protocol17 (u : Batch) (a : Claim u.gates → History M → Prefixed u g)
    (b : Claim u.gates → History M → Switching u h) :
    Checks a b (HayatePublic.prefixed u) (HayatePublic.switching u)
      (HayateVisible.main17 prof u) (HayateVisible.switching prof u)
      (HayateStagePrefix.main prof u.rows17) (HayateStagePrefix.key prof u.size) :=
  pair _ _ _ _ _ _ _ _ (linked_covers _ _ _ _ _) (linked_covers _ _ _ _ _)
    (batch u).2.1 (batch u).2.2

theorem one16 (a : Claim 1 → History M → HayateSingle.Fused g)
    (b : Claim 1 → History M → HayateSingle.Switching h) :
    Checks a b HayatePublic.single16 HayatePublic.singleKey
      (HayateVisible.single16 prof) (HayateVisible.singleKey prof)
      (HayateStagePrefix.main prof 162) (HayateStagePrefix.key prof (g := 1) (by decide)) :=
  pair _ _ _ _ _ _ _ _ (linked_covers _ _ _ _ _) (linked_covers _ _ _ _ _)
    single.1 single.2.2

theorem one17 (a : Claim 1 → History M → HayateSingle.Prefixed g)
    (b : Claim 1 → History M → HayateSingle.Switching h) :
    Checks a b HayatePublic.single17 HayatePublic.singleKey
      (HayateVisible.single17 prof) (HayateVisible.singleKey prof)
      (HayateStagePrefix.main prof 156) (HayateStagePrefix.key prof (g := 1) (by decide)) :=
  pair _ _ _ _ _ _ _ _ (linked_covers _ _ _ _ _) (linked_covers _ _ _ _ _)
    single.2.1 single.2.2

end
end FormalProof4FHE.HasteBoots.HayateAttached
