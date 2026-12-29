module
public import FormalProof4FHE.HasteBoots.HayateAnnounce
public import FormalProof4FHE.HasteBoots.HayateVisible

@[expose] public section
/-!
# Registered interactive knowledge estimates for both layouts

Registration uses a single parser of the messages through the current
prover turn. The parser returns data for the phase, including its
previous tapes. It has no access to the current response. The data
contains the appropriate prefix of prover messages and received words.
It contains no supplied exceptional set or soundness certificate.
-/
namespace FormalProof4FHE.HasteBoots.HayateTyped

open HayateKnowledge (History)
open HayateRole (Role Result)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateExecution (bill)
open HayateRolePrefix (Seen)
open HayateInteractive (game)
open HayateAnnounce (Schema Parser registered)
open HayateCompiler (Estimate)
open HayateHalting (Fits batch single)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

variable {M P X Y P' X' Y' : Type} {k r d g j n r' d' g' j' n' : ℕ}
    {bs xs ys bs' xs' ys' : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    (a : Claim k → History M → P) (b : Claim k → History M → P')
    (left : Certificate main) (right : Certificate key)
    (m : Seen v) (s : Seen w)

def schema : Schema (game a b left right) := by
  let first := m.pull (fun z : Claim k × History M => a z.1 z.2)
  let second := s.pull
    (fun z : (Claim k × History M) × Result X Y j n => b z.1.1 z.1.2)
  refine first.bind _ ?_
  exact second.map (B := Result X Y j n × Result X' Y' j' n') (fun z y => (z.2,y))

theorem pq128 (hm : Fits (bill v)) (hk : Fits (bill w))
    (parse : Parser (schema a b left right m s)) :
    Estimate (registered (game a b left right) (schema a b left right m s) parse) :=
  HayateAnnounce.pq128 _ _ (HayateInteractive.recovers a b left right)
    (HayateInteractive.rounds a b left right hm hk)

theorem of_complete (hm : Fits (bill v)) (hk : Fits (bill w))
    (parse : Parser (schema a b left right m s))
    (all : ∀ c t, t.length = (bill v ++ bill w).length → (game a b left right).complete c t →
      HayateAnnounce.displayed (schema a b left right m s) parse c t) :
    Estimate (game a b left right) :=
  HayateCompiler.pq128 a b _ _ hm hk (HayateAnnounce.complete _ _ all)

variable {h : ℕ} (prof : Protocol16BlowupProfile)

theorem protocol16 (u : Batch) (a : Claim u.gates → History M → Fused u g)
    (b : Claim u.gates → History M → Switching u h)
    (parse : Parser (schema a b (HayatePublic.fused u) (HayatePublic.switching u)
      (HayateVisible.main16 prof u) (HayateVisible.switching prof u))) :
    Estimate (registered (game a b (HayatePublic.fused u) (HayatePublic.switching u))
      (schema a b (HayatePublic.fused u) (HayatePublic.switching u)
        (HayateVisible.main16 prof u) (HayateVisible.switching prof u)) parse) :=
  pq128 a b _ _ (HayateVisible.main16 prof u) (HayateVisible.switching prof u)
    (batch u).1 (batch u).2.2 parse

theorem protocol17 (u : Batch) (a : Claim u.gates → History M → Prefixed u g)
    (b : Claim u.gates → History M → Switching u h)
    (parse : Parser (schema a b (HayatePublic.prefixed u) (HayatePublic.switching u)
      (HayateVisible.main17 prof u) (HayateVisible.switching prof u))) :
    Estimate (registered (game a b (HayatePublic.prefixed u) (HayatePublic.switching u))
      (schema a b (HayatePublic.prefixed u) (HayatePublic.switching u)
        (HayateVisible.main17 prof u) (HayateVisible.switching prof u)) parse) :=
  pq128 a b _ _ (HayateVisible.main17 prof u) (HayateVisible.switching prof u)
    (batch u).2.1 (batch u).2.2 parse

theorem one16 (a : Claim 1 → History M → HayateSingle.Fused g)
    (b : Claim 1 → History M → HayateSingle.Switching h)
    (parse : Parser (schema a b HayatePublic.single16 HayatePublic.singleKey
      (HayateVisible.single16 prof) (HayateVisible.singleKey prof))) :
    Estimate (registered (game a b HayatePublic.single16 HayatePublic.singleKey)
      (schema a b HayatePublic.single16 HayatePublic.singleKey
        (HayateVisible.single16 prof) (HayateVisible.singleKey prof)) parse) :=
  pq128 a b _ _ (HayateVisible.single16 prof) (HayateVisible.singleKey prof)
    single.1 single.2.2 parse

theorem one17 (a : Claim 1 → History M → HayateSingle.Prefixed g)
    (b : Claim 1 → History M → HayateSingle.Switching h)
    (parse : Parser (schema a b HayatePublic.single17 HayatePublic.singleKey
      (HayateVisible.single17 prof) (HayateVisible.singleKey prof))) :
    Estimate (registered (game a b HayatePublic.single17 HayatePublic.singleKey)
      (schema a b HayatePublic.single17 HayatePublic.singleKey
        (HayateVisible.single17 prof) (HayateVisible.singleKey prof)) parse) :=
  pq128 a b _ _ (HayateVisible.single17 prof) (HayateVisible.singleKey prof)
    single.2.1 single.2.2 parse

end
end FormalProof4FHE.HasteBoots.HayateTyped
