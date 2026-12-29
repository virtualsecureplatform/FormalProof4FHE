module
public import FormalProof4FHE.HasteBoots.HayateStatementPair
public import FormalProof4FHE.HasteBoots.HayateStatementTransfer

@[expose] public section
/-!
# What both verifier inspections yield on the original input pair

The role addresses, exact statement bytes and leaf checks in this
result are read from one book on one execution. The proof only uses
the schedule equality for the selected two roles.
-/
namespace FormalProof4FHE.HasteBoots.HayateCombinedPages

open HayateLocations (Version)
open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateStatementTransfer (packet)
open HayateOpeningPage (reached previous)
open HayateStatementPair (Shared shared)
open HayateParameterLog (Parameters)
open HayateDrawPlan (requests)
open HayateDrawCharges (charges)
open HayateLeafPages (Equations)
open HayateLeafCheck (complete included)
open HayateBookOrder (Ordered pages)
open HayateOpeningIndex (beginAt bound)
open HayateArchive (calls)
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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 23500

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g n g' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g 17 n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Update cert} {u' : Update cert'}
    {a : Early v} {b : Late v} {a' : Early w} {b' : Late w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    {first : Fields u a b} {second : Fields u' a' b'}
    (rot : Binding (HayatePublicMessages.main prof size small) first)
    (sw : Binding (HayatePublicMessages.key prof size small) second)
    (pre : Bool) (domain : 34 ≤ m) (out : Packet S P P' prof r k)

variable (ver : Version) (pk : Key) (params : Parameters) (e : ℕ) (z : State m S)

def Both (v : P → Role r 18 g 17 n (mainBill r) X Y xs ys)
    (w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys') :=
  let value := out z.1
  let off := (bill v).length
  ∃ t p q, value.2 = some t ∧
    reached v z.2 domain 0 p ∧ reached w z.2 domain off q ∧
    Shared ver small pk value.1 p q params e (cache z.2)
      (previous v z.2 domain 0) (previous w z.2 domain off) ∧
    Equations HayateLookupRequests.main true (v t.rotation)
      (tapes z.2 domain 0 (bill v)) p ∧
    Equations HayateLookupRequests.key false (w t.switching)
      (tapes z.2 domain off (bill w)) q

variable (cost : charges (requests pre k prof) = bill v ++ bill w)
    (order : Ordered z.2)

include cost order

theorem paired (ok : complete size small
    (rot.restrict (HayateLoggedReader.main small params e (rotation ver k small pk)))
    (sw.restrict (HayateLoggedReader.key small ver params e (switching ver k small pk)))
    pre domain (packet ver out) z) :
    Both small domain out ver pk params e z v w := by
  obtain ⟨schedule,t,eq,left,right⟩ := ok
  obtain ⟨p,hp,a,u⟩ := HayateStatementAudit.first rot _ t.rotation (out z.1).1 z.2 domain 0
    ver small pk params e left
  obtain ⟨q,hq,b,u'⟩ := HayateStatementAudit.second sw _ t.switching (out z.1).1 z.2 domain
    (bill v).length ver small pk params e right
  refine ⟨t,p,q,eq,hp,hq,shared ?_ a b,u,u'⟩
  have len := HayateScheduleCheck.count cost schedule
  exact pages order (by have := bound v; dsimp; omega) (by have := bound w; dsimp; omega) hp hq

theorem outside (regular : ¬ flagged (bill v) (bill w) z.2)
    (free : ¬ Collision (cache z.2)) (ok : included size small
      (rot.restrict (HayateLoggedReader.main small params e (rotation ver k small pk)))
      (sw.restrict (HayateLoggedReader.key small ver params e (switching ver k small pk)))
      pre domain (packet ver out) z) :
    Both small domain out ver pk params e z v w :=
  paired size small rot sw pre domain out ver pk params e z cost order
    ((ok.resolve_left regular).resolve_left free)

end
end FormalProof4FHE.HasteBoots.HayateCombinedPages
