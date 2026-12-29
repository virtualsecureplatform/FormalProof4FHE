module
public import FormalProof4FHE.HasteBoots.HayateProfileRun
public import FormalProof4FHE.HasteBoots.HayateStatementSecurity
public import FormalProof4FHE.HasteBoots.HayateRemoveInspection

@[expose] public section
/-!
# The trusted-profile verifier and ordinary acceptance

The first bound covers the verifier with local inspection. The log
conclusion holds on every successful regular path. The two transfers
give the original decision with either exact inclusion or an explicit
budget for accepted executions outside the inspection.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileResult

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open HayateLocations (Version)
open HayateStatementWords (Key)
open HayateStatementReader (rotation switching)
open HayateParameterBytes (parameters)
open HayateStatementTransfer (packet)
open HayateProfileBytes (app)
open HayatePublicClaim (normal)
open HayateDrawPlan (requests)
open HayateDrawCharges (charges)
open HayateArchive (cache flagged)
open HayateStage (mainBill keyBill)
open HayateObserved (Packet)
open HayateClaimBinding (Binding)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Collision)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateSubmissions (Fields)
open HayateExecution (bill)
open HayateFullEvents (Holds)
open HayateFull (Integrity probability)
open HayateRemoveInspection (gap)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateCommands (Driver Mode verifier)
open HayateCommandRun (setup)
open HayateCommandSecurity (output)
open HayateReference (machine start claim finish)
open HayateProfileGuard (inspect Confirmed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2450000
set_option maxRecDepth 25500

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
    (pre : Bool) (domain : 34 ≤ m)

variable (ver : Version) (pk : Key) (e : ℕ) (wire : S → Input)
    (fallback : Claim k) (out : Packet S P P' prof r k)

def trusted (wire : S → Input) : Option (Mode S) → Input
  | some (.ready _ z) => wire z
  | _ => []

theorem normalized : packet ver (output fallback out) =
    output (normal ver fallback) (packet ver out) := by
  funext z
  rcases z with _|(_|_) <;> rfl

def check := inspect size small rot sw pre domain (output fallback out) ver pk e (trusted wire)

def report (fallback : Claim k) (out : Packet S P P' prof r k) (s : Option (Mode S)) :=
  (output fallback out s).1

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ}
    (driver : Driver S) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → Digest × S) (verify : S → Prop)

local notation "tested" => check size small rot sw pre domain ver pk e wire fallback out
local notation "pass" => (fun z : HayateArchive.State m (Option (Mode S)) => finish verify (Prod.fst z))

structure Guarantee : Prop where
  inspected : Integrity (machine driver) steps p q (start app init)
    (fun z => pass z ∧ tested z) (claim fallback out)
  evidence : ∀ (world : World) (input : Digest × S),
    let vfy := verifier m driver
    let s := HayateCommandRun.begin app input
    let z := HayateArchive.result vfy world s steps
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → pass z → tested z →
    Confirmed small domain (output fallback out) ver pk (trusted wire) z input.1
      (HayateDigestLog.asked vfy world s steps) v w
  ordinary : Holds (machine driver) steps (start app init) pass tested →
    Integrity (verifier m driver) steps p q (setup app init) (finish verify) (report fallback out)
  pq128 : gap (verifier m driver) steps p q (setup app init) (finish verify) tested ≤ 7/2^131 →
    probability (verifier m driver) steps p q (setup app init) (finish verify)
      (report fallback out) HayateSecurity.fails ≤ 1/2^128 ∧
    probability (verifier m driver) steps p q (setup app init) (finish verify)
      (report fallback out) (fun c => HayateExtractor.recover c = none) ≤ 1/2^128

theorem prove (cost : charges (requests pre k prof) = bill v ++ bill w)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small))
    (h : Integrity (machine driver) steps p q (start app init)
      (HayateLeafCheck.accept size small
        (rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk)))
        (sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk)))
        pre domain (output (normal ver fallback) (packet ver out)) (finish verify))
      (claim fallback out)) :
    Guarantee size small rot sw pre domain ver pk e wire fallback out driver p steps q init verify := by
  rw [← normalized] at h
  have bound : Integrity (machine driver) steps p q (start app init)
      (fun z => pass z ∧ tested z) (claim fallback out) :=
    HayateDecodedCheck.secured (machine driver) steps p q (start app init) pass
      (HayateReference.recorded driver app steps init verify) (claim fallback out) tested _
      (HayateProfileGuard.covered size small rot sw pre domain (output fallback out)
        ver pk e (trusted wire)) h
  have read := HayateReference.reads driver app steps init verify
  refine ⟨bound,?_,HayateRemoveInspection.transfer _ _ _ _ _ _ read tested (report fallback out) bound,
    HayateRemoveInspection.pq128 _ _ _ _ _ _ read tested (report fallback out) bound⟩
  intro world input _ _ _ regular free ok success
  exact HayateProfileRun.observed size small rot sw pre domain ver pk e driver world input steps
    (output fallback out) (trusted wire) verify cost rotates switches regular free ⟨ok,success⟩

end
end FormalProof4FHE.HasteBoots.HayateProfileResult
