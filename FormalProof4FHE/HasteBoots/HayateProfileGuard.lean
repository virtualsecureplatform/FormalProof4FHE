module
public import FormalProof4FHE.HasteBoots.HayateCombinedPages
public import FormalProof4FHE.HasteBoots.HayateParameterReceipt
public import FormalProof4FHE.HasteBoots.HayateProfileHeader
public import FormalProof4FHE.HasteBoots.HayateRootEvidence
public import FormalProof4FHE.HasteBoots.HayateBookOrigin
public import FormalProof4FHE.HasteBoots.HayateStatementPages

@[expose] public section
/-!
# Checking a trusted setup against both public statements

The supplementary check uses the first opening address. It supplies
the trusted setup bytes, the profile and the six remaining receipts.
Both role logs already include the source matrix hash checks.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileGuard

open InputIndexedOracle (Input)
open HayateParameterBytes (parameters)
open HayateParameterReceipt (Extra)
open HayateProfileHeader (header)
open HayateDigestLog (logged)
open HayateSetupBytes (expected Receipts)
open HayatePayload (parent)
open HayateParentBytes (readMain)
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

variable (ver : Version) (pk : Key) (e : ℕ) (wire : S → Input) (z : State m S)

def support (v : P → Role r 18 g 17 n (mainBill r) X Y xs ys) :=
  ∃ t p id x, (out z.1).2 = some t ∧ reached v z.2 domain 0 p ∧
    readMain ver k small (parent p) = some x ∧ header prof id <+: parent p ∧
    wire z.1 = expected id x.1 ∧ Extra (logged (cache z.2)) id x t.main t.key

def inspect :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨
    complete size small
      (rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk)))
      (sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk)))
      pre domain (packet ver out) z ∧ support small domain out ver wire z v

def accept (verify : S → Prop) (z : State m S) :=
  verify z.1 ∧ inspect size small rot sw pre domain out ver pk e wire z

theorem covered (ok : inspect size small rot sw pre domain out ver pk e wire z) :
    included size small
      (rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk)))
      (sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk)))
      pre domain (packet ver out) z :=
  ok.imp_right fun h => h.imp_right And.left

/-- Evidence on the very same pair of pages as the numerical leaf checks. -/
def Confirmed (id : NativeRootMessage.Digest) (test : HayateDigestLog.Test)
    (v : P → Role r 18 g 17 n (mainBill r) X Y xs ys)
    (w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys') :=
  let value := out z.1
  let off := (bill v).length
  ∃ t p q, ∃ (x : HayateParentBytes.Primary ver k) (y : HayateParentBytes.Secondary ver k),
    value.2 = some t ∧
    reached v z.2 domain 0 p ∧ reached w z.2 domain off q ∧
    header prof id <+: parent p ∧ header prof id <+: parent q ∧
    HayateStatementPages.Seen ver prof id z.2 domain 0 (bill v) small x (fun _ => True) ∧
    HayateStatementPages.Seen ver prof id z.2 domain off (bill w) small x
      (fun u => HayateParentBytes.readKey ver k small (parent u) = some y) ∧
    wire z.1 = expected id x.1 ∧
    HayateStatementEvidence.Main small pk value.1 p x ∧
    HayateStatementEvidence.Both small pk value.1 q x y ∧
    HayateRootEvidence.Connected small p q x y t.main t.key ∧
    t.main.check.verify (cache z.2) (HayateCommitted.suffix (v t.rotation)
      (tapes z.2 domain 0 (bill v))) ∧
    (t.key.check small).verify (cache z.2) (HayateCommitted.suffix (w t.switching)
      (tapes z.2 domain off (bill w))) ∧
    Extra test id x t.main t.key ∧ Receipts test (parameters prof) x.1 x.2.1 ∧
    Equations HayateLookupRequests.main true (v t.rotation)
      (tapes z.2 domain 0 (bill v)) p ∧
    Equations HayateLookupRequests.key false (w t.switching)
      (tapes z.2 domain off (bill w)) q

theorem checked (cost : charges (requests pre k prof) = bill v ++ bill w)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small))
    {caller : NativeRootMessage.Digest} (origin : HayateBookOrigin.Started z.2 caller)
    (order : Ordered z.2) (regular : ¬ flagged (bill v) (bill w) z.2)
    (free : ¬ Collision (cache z.2))
    (ok : inspect size small rot sw pre domain out ver pk e wire z) :
    Confirmed small domain out ver pk wire z caller (logged (cache z.2)) v w := by
  obtain ⟨full,extra⟩ := (ok.resolve_left regular).resolve_left free
  obtain ⟨t,p,q,et,hp,hq,both,eqs⟩ := HayateCombinedPages.paired
    size small rot sw pre domain out ver pk (parameters prof) e z cost order full
  obtain ⟨le,x,y,d,d',ctx,ctx',a,b,_,later,hr,hs,_,_,rp,rq⟩ := both
  obtain ⟨scheduled,s,es,mainOk,keyOk⟩ := full
  have same : t = s := Option.some.inj (et.symm.trans es)
  subst s
  have root := HayateOpeningHeader.at_page rotates mainOk hp rp
  have last := HayateOpeningHeader.at_page switches keyOk hq rq
  have roots : HayateRootEvidence.Connected small p q x y t.main t.key :=
    ⟨d,d',later,root,last⟩
  obtain ⟨t',p',id,x',et',hp',hx',head,input,rest⟩ := extra
  have same : t = t' := Option.some.inj (et.symm.trans et')
  subst t'
  unfold reached at hp hp'
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  have hx := (HayateParentBytes.main_exact ..).mpr a.bytes
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  have len := HayateScheduleCheck.count cost scheduled
  have first := HayateBookOrigin.at_page origin (by have := bound v; dsimp; omega) hp head
  subst caller
  have left := HayateStatementPages.first rot _ t.rotation (out z.1).1 z.2 domain 0
    ver small pk (parameters prof) e _ _ order (by omega) mainOk hp head a
  have right := HayateStatementPages.second sw _ t.switching (out z.1).1 z.2 domain
    (bill v).length ver small pk (parameters prof) e _ _ order (by omega) keyOk hq (head.trans le) b
  exact ⟨t,p,q,x,y,et,hp,hq,head,head.trans le,left,right,input,a,b,roots,
    mainOk.2.1,keyOk.2.1,rest,
    HayateParameterReceipt.all _ _ _ _ _ hr hs a.valid b.repeats rest,eqs⟩

end
end FormalProof4FHE.HasteBoots.HayateProfileGuard
