module
public import FormalProof4FHE.HasteBoots.HayateOnlineGrowth

@[expose] public section
/-!
# Transport of the complete online guard

The first opening page, the setup comparisons, the role messages
and all sampled checks are kept on the same packet.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofGuard

open HayateByteDomain (left)
open HayateNamed (aligned passes)
open HayateLookupRequests (Spec)
open HayateLeafPages (Equations Pages)
open HayateOpeningIndex (beginAt)
open HayateCommitted (suffix)
open HayateStage (mainBill keyBill)
open HayateArchive (Book State cache ids tapes flagged)
open HayateObserved (Packet)
open HayateClaimBinding (Binding)
open HayateHistory (read)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Collision)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayatePublication (Index)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents sent)
open HayateExecution (bill)
open HayateOnlineGrowth (Keeps restrict role)
open HayateProofBook (Part)
open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateParameterBytes (parameters)
open HayatePreprocess (Setup)
open HayateLocations (Version count)
open HayateOnlineGuard (ready)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 23500

variable {m k : ℕ} (ver : Version) {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g n g' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role (count ver k) 18 g 17 n (mainBill (count ver k)) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Update cert} {u' : Update cert'}
    {a : Early v} {b : Late v} {a' : Early w} {b' : Late w}
    (size : (count ver k) ≤ 138*1024+192) (small : k ≤ 1024)
    {first : Fields u a b} {second : Fields u' a' b'}
    (rot : Binding (HayatePublicMessages.main prof size small) first)
    (sw : Binding (HayatePublicMessages.key prof size small) second)

    (pre : Bool) (domain : 34 ≤ m) (out : Packet S P P' prof (count ver k) k)
    (pk : Key) (e : ℕ)

variable (base : Keeps rot) (other : Keeps sw)
    {short full : Book m} (same : Part short full) (free : ¬ Collision (cache full))
    (state : S) (setup : Setup)

local notation "mainRule" =>
  rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk))
local notation "keyRule" =>
  sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk))

include base other same free
theorem restore
    (ok : ready ver size small rot sw pre domain out pk e (state,short) setup) :
    ready ver size small rot sw pre domain out pk e (state,full) setup := by
  have r : Keeps mainRule := by
    apply restrict _ _ base
    intro db fin le c z l h
    exact HayateReceiptGrowth.rotation le h
  have s : Keeps keyRule := by
    apply restrict _ _ other
    intro db fin le c z l h
    exact HayateReceiptGrowth.switching le h
  obtain ⟨sched,eq,t,p,x,found,hp,hx,head,cmp,one,two⟩ := ok
  refine ⟨?_,eq,t,p,x,found,?_,hx,head,cmp,?_,?_⟩
  · change HayateScheduleCheck.scheduled prof pre k full
    rw [HayateScheduleCheck.scheduled,← same.names]
    exact sched
  · change HayateOpeningPage.reached v full domain 0 p
    change HayateOpeningPage.reached v short domain 0 p at hp
    rw [HayateOpeningPage.reached,HayateProofBook.identifiers same] at hp
    exact (read _).keeps same.hashes free hp
  · refine role HayateLookupRequests.main true mainRule (t.main,t.key) t.rotation
      (HayatePublicClaim.normal ver (out state).1) domain 0 same free r ?_ one
    dsimp only [HayatePublicMessages.main,HayateParcel.main,HayateCommitted.main]
    exact HayateOpeningGrowth.main same.hashes t.main
  refine role HayateLookupRequests.key false keyRule (t.main,t.key) t.switching
    (HayatePublicClaim.normal ver (out state).1) domain (bill v).length same free s ?_ two
  dsimp only [HayatePublicMessages.key,HayateParcel.key,HayateCommitted.key]
  exact HayateOpeningGrowth.key same.hashes t.key small

end
end FormalProof4FHE.HasteBoots.HayateProofGuard
