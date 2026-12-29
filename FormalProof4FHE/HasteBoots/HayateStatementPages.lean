module
public import FormalProof4FHE.HasteBoots.HayateStatementContinuity
public import FormalProof4FHE.HasteBoots.HayateStatementAudit

@[expose] public section
/-!
# What must already be public at every request

Both segments see the same profile, identifier and rotation payload.
The switching payload is present from the first request of its own
segment. No early availability of a direct borrow trailer is required.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementPages

open HayateStatementContinuity (At relative same)
open NativeRootMessage (Digest)
open HayateArchive (calls)
open HayateBookOrder (Ordered)
open HayatePayload (parent)
open HayateHistory (Page)
open HayateParentBytes (Primary Secondary readMain readKey main_exact key_exact)
open HayateProfileHeader (header)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateStatementEvidence (Initial Final primary switched)
open HayateOpeningPage (reached previous enough at_opening)
open HayateParameterLog (Parameters)
open HayateLocations (Version)
open HayatePublicClaim (normal)
open HayateArchive (Book cache tapes)
open HayateLeafPages (Equations)
open HayateClaimBinding (Binding)
open HayateLeafCheck (inspected)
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
set_option maxHeartbeats 1900000
set_option maxRecDepth 22500

variable {P X Y : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs} {s : Contents fmt} {f : Fields u a b}

variable {m : ℕ} (rule : Binding s f) (x : s.Source) (p : P) (c : Claim k)
    (rdr : Book m) (domain : 34 ≤ m) (off : ℕ) (ver : Version)
    (small : k ≤ 1024) (key : Key) (params : Parameters) (e : ℕ)

variable {t : ℕ} (spec : Fin (j+1) → HayateLookupRequests.Spec t) (lift : Bool)
    {z : Page} {prof : Protocol16BlowupProfile} {id : Digest}

def Seen (prof : Protocol16BlowupProfile) (id : Digest) (rdr : Book m) (domain : 34 ≤ m)
    (off : ℕ) (plan : List Bool) (small : k ≤ 1024) (primary : Primary ver k)
    (extra : Page → Prop) :=
  ∀ i : Fin plan.length, ∃ z, At rdr domain off plan i z ∧ header prof id <+: parent z ∧
    readMain ver k small (parent z) = some primary ∧ extra z

theorem first {primary : Primary ver k}
    (order : Ordered rdr) (fits : off+(bill v).length ≤ (calls rdr).length)
    (ok : inspected spec lift
      (rule.restrict (HayateLoggedReader.main small params e (rotation ver k small key)))
      x p (normal ver c) rdr domain off)
    (atZ : reached v rdr domain off z) (hd : header prof id <+: parent z)
    (start : HayateStatementEvidence.Main small key c z primary) :
    Seen ver prof id rdr domain off (bill v) small primary (fun _ => True) := by
  intro i
  obtain ⟨u,atU,⟨_,h,eq,_⟩,_⟩ := ok.2.2.2 i
  obtain ⟨a,_,_,read,_⟩ := (HayateStatementReader.primary ..).mp eq
  have rel := relative (i := i) (j := ⟨_,HayateOpeningIndex.bound v⟩) order fits atU atZ
  obtain ⟨pr,rfl⟩ := same rel hd read ((main_exact ..).mpr start.bytes)
  exact ⟨u,atU,pr,read,trivial⟩

theorem second {primary : Primary ver k} {secondary : Secondary ver k}
    (order : Ordered rdr) (fits : off+(bill v).length ≤ (calls rdr).length)
    (ok : inspected spec lift
      (rule.restrict (HayateLoggedReader.key small ver params e (switching ver k small key)))
      x p (normal ver c) rdr domain off)
    (atZ : reached v rdr domain off z) (hd : header prof id <+: parent z)
    (start : HayateStatementEvidence.Both small key c z primary secondary) :
    Seen ver prof id rdr domain off (bill v) small primary
      (fun w => readKey ver k small (parent w) = some secondary) := by
  intro i
  obtain ⟨u,atU,⟨_,h,eq,_⟩,_⟩ := ok.2.2.2 i
  obtain ⟨a,b,_,_,read,next,_⟩ := (HayateStatementReader.secondary ..).mp eq
  have rel := relative (i := i) (j := ⟨_,HayateOpeningIndex.bound v⟩) order fits atU atZ
  obtain ⟨pr,rfl⟩ := same rel hd read ((main_exact ..).mpr start.bytes)
  obtain rfl := HayateStatementContinuity.secondary rel next ((key_exact ..).mpr start.second)
  exact ⟨u,atU,pr,read,next⟩

end
end FormalProof4FHE.HasteBoots.HayateStatementPages
