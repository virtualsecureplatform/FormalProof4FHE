module
public import FormalProof4FHE.HasteBoots.HayateConcrete
public import FormalProof4FHE.HasteBoots.HayateOnlineComparison

@[expose] public section
/-!
# Concrete error bound for verifier-generated setup

The two conclusions describe an inspected execution and the
comparison to the original decision. Both charge the actual
call budget, including initialization in the same byte world.
-/
namespace FormalProof4FHE.HasteBoots.HayateConcretePublicResult

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open HayateLocations (Version count)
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
open HayateFull (probability)
open HayateQueryEvents (Within)
open HayateConcrete (error)
open HayateSecurity (fails)
open HayateRemoveInspection (gap)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateCommands (Driver Mode)
open HayateCommandSecurity (output)
open HayateReference (claim finish)
open HayateArchive (capture boot)
open HayatePublicStart (verifier start run)
open HayateOnlineResult (check)
open HayateLeafCheck (Sufficient)
open HayatePublicMessages (policy scheme)
open HayateProfileGuard (Confirmed)
open HayateProfileResult (trusted report)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State driver actual wire load)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2450000
set_option maxRecDepth 25500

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
    (pre : Bool) (domain : 34 ≤ m)
    (pk : Key) (e : ℕ) (fallback : Claim k)
    (out : Packet (State S) P P' prof (count ver k) k)

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ}
    (d : Setup → Driver S) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : State S → Prop)

local notation "tested" => check ver size small rot sw pre domain pk e fallback out
local notation "base" => HayateProfileResult.check size small rot sw pre domain ver pk e wire fallback out
local notation "pass" => (fun z : HayateArchive.State m (Option (Mode (State S))) =>
  finish verify (Prod.fst z))
local notation "drv" => verifier m prof d
local notation "budget" => (cost prof + steps)
local notation "initial" => (start prof pk ∘ init)

local notation "mainRule" =>
  rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk))
local notation "keyRule" =>
  sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk))

variable (blind : rot.pub = HayatePackedCertificates.blind ver)
    (keys : sw.pub = HayatePackedCertificates.key ver) (limit : 1830 ≤ m)

variable (calls : ℕ)

structure Bound : Prop where
  inspected : probability (capture drv) budget p q (boot initial)
    (fun z => pass z ∧ tested z) (claim fallback out) fails ≤ error q calls
  ordinary : probability drv budget p q initial (finish verify)
      (report fallback out) fails ≤
    gap drv budget p q initial (finish verify) tested + error q calls

include blind keys limit

theorem prove (height : n+1 ≤ 31) (height' : n'+1 ≤ 31)
    (plan : charges (requests pre k prof) = bill v ++ bill w)
    (front : Sufficient HayateLookupRequests.main true mainRule)
    (back : Sufficient HayateLookupRequests.key false keyRule)
    (sound : ∀ accept,
      HayateConformance.Conforms size small
        (scheme u a b (HayateStagePrefix.main prof (count ver k)) (by decide) height)
        (scheme u' a' b' (HayateStagePrefix.key prof small) (by decide) height')
        domain (HayateInspection.report (packet ver (output fallback out)))
        (capture drv) budget (boot initial) accept →
      (∀ z, accept z → pass z) →
      probability (capture drv) budget p q (boot initial) accept
        (fun z => (packet ver (output fallback out) z.1).1) fails ≤ error q calls) :
    Bound ver size small rot sw pre domain pk e fallback out d p steps q init verify calls := by
  have read := HayatePublicStart.reads m prof pk d steps init verify
  have linked := HayatePublicStart.linked m prof pk d steps limit init verify
  have recd := HayateDriverHistory.recorded _ _ _ _ read
  have full := sound _ (HayateInspection.conforms size small
    (policy (HayatePublicMessages.main prof size small) first (by decide) height (mainRule).parse)
    (policy (HayatePublicMessages.key prof size small) second (by decide) height' (keyRule).parse)
    domain (packet ver (output fallback out)) drv budget initial (finish verify) read linked) (fun _ h => h.1)
  have cover := HayatePublicPaths.cover ver size small rot sw pre domain pk e fallback out
    d steps init verify blind keys limit height height' plan front back
  have bound := HayateCheckedPaths.smaller (capture drv) budget p q (boot initial) pass
    recd (fun z => (packet ver (output fallback out) z.1).1) tested _ cover fails
  have eq := HayateStatementTransfer.event ver (capture drv) budget p q (boot initial)
    (fun z => pass z ∧ tested z) (claim fallback out)
    (fun z => (packet ver (output fallback out) z.1).1) (fun _ => rfl)
    fails (HayatePublicClaim.failure ver)
  have inspected := eq.le.trans (bound.trans full)
  exact ⟨inspected, (HayateRemoveInspection.cost drv budget p q initial (finish verify) read
    tested (report fallback out) fails).trans (add_le_add le_rfl inspected)⟩

end
end FormalProof4FHE.HasteBoots.HayateConcretePublicResult
