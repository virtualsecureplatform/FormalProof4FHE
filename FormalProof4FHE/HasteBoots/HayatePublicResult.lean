module
public import FormalProof4FHE.HasteBoots.HayateOnlineComparison

@[expose] public section
/-!
# Integrity with verifier-generated public setup

The initialization no longer has a profile digest as an extra
argument. The verifier constructs the cursor and both key groups
in the same byte world. Its clock includes the full setup cost.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicResult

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
open HayateFull (Integrity probability)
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

structure Guarantee : Prop where
  inspected : Integrity (capture drv) budget p q (boot initial)
    (fun z => pass z ∧ tested z) (claim fallback out)
  equivalent : ∀ (world : World) (input : S),
    let z := run m prof pk d world input steps
    pass z → (tested z ↔ base z)
  evidence : ∀ (world : World) (input : S),
    let z := run m prof pk d world input steps
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → pass z → tested z →
    Confirmed small domain (output fallback out) ver pk (trusted wire) z
      (HayatePublicStart.id prof world)
      (HayateDigestLog.asked drv world (start prof pk input) budget) v w
  ordinary : Holds (capture drv) budget (boot initial) pass tested →
    Integrity drv budget p q initial (finish verify) (report fallback out)
  pq128 : gap drv budget p q initial (finish verify) tested ≤ 7/2^131 →
    probability drv budget p q initial (finish verify)
      (report fallback out) HayateSecurity.fails ≤ 1/2^128 ∧
    probability drv budget p q initial (finish verify)
      (report fallback out) (fun c => HayateExtractor.recover c = none) ≤ 1/2^128

include blind keys limit

theorem proveWith (height : n+1 ≤ 31) (height' : n'+1 ≤ 31)
    (plan : charges (requests pre k prof) = bill v ++ bill w)
    (front : Sufficient HayateLookupRequests.main true mainRule)
    (back : Sufficient HayateLookupRequests.key false keyRule)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small))
    (sound : ∀ accept,
      HayateConformance.Conforms size small
        (scheme u a b (HayateStagePrefix.main prof (count ver k)) (by decide) height)
        (scheme u' a' b' (HayateStagePrefix.key prof small) (by decide) height')
        domain (HayateInspection.report (packet ver (output fallback out)))
        (capture drv) budget (boot initial) accept →
      (∀ z, accept z → pass z) →
      Integrity (capture drv) budget p q (boot initial) accept
        (fun z => (packet ver (output fallback out) z.1).1)) :
    Guarantee ver size small rot sw pre domain pk e fallback out d p steps q init verify := by
  have read := HayatePublicStart.reads m prof pk d steps init verify
  have linked := HayatePublicStart.linked m prof pk d steps limit init verify
  have recd := HayateDriverHistory.recorded _ _ _ _ read
  have full := sound _ (HayateInspection.conforms size small
    (policy (HayatePublicMessages.main prof size small) first (by decide) height (mainRule).parse)
    (policy (HayatePublicMessages.key prof size small) second (by decide) height' (keyRule).parse)
    domain (packet ver (output fallback out)) drv budget initial (finish verify) read linked) (fun _ h => h.1)
  have bound := HayateStatementTransfer.transfer ver (capture drv) budget p q
    (boot initial) _ (claim fallback out) _ (fun _ => rfl) full
  have cover := HayatePublicPaths.cover ver size small rot sw pre domain pk e fallback out
    d steps init verify blind keys limit height height' plan front back
  have inspected := HayateCheckedPaths.transfer (capture drv) budget p q (boot initial) pass
    recd (claim fallback out) tested _ cover bound
  exact ⟨inspected,
    HayateOnlineComparison.equivalent ver size small rot sw pre domain pk e fallback out
      d steps verify blind keys limit plan rotates switches,
    HayatePublicPaths.evidence ver size small rot sw pre domain pk e fallback out
      d steps verify blind keys limit plan rotates switches,
    HayateRemoveInspection.transfer _ _ _ _ _ _ read tested (report fallback out) inspected,
    HayateRemoveInspection.pq128 _ _ _ _ _ _ read tested (report fallback out) inspected⟩

theorem prove (height : n+1 ≤ 31) (height' : n'+1 ≤ 31)
    (plan : charges (requests pre k prof) = bill v ++ bill w)
    (front : Sufficient HayateLookupRequests.main true mainRule)
    (back : Sufficient HayateLookupRequests.key false keyRule)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small))
    (sound : ∀ accept,
      HayateConformance.Conforms size small
        (scheme u a b (HayateStagePrefix.main prof (count ver k)) (by decide) height)
        (scheme u' a' b' (HayateStagePrefix.key prof small) (by decide) height')
        domain (HayateInspection.report (packet ver (output fallback out)))
        (capture drv) budget (boot initial) accept →
      Integrity (capture drv) budget p q (boot initial) accept
        (fun z => (packet ver (output fallback out) z.1).1)) :
    Guarantee ver size small rot sw pre domain pk e fallback out d p steps q init verify := by
  exact proveWith ver size small rot sw pre domain pk e fallback out d p steps q init verify
    blind keys limit height height' plan front back rotates switches
    (fun accept ok _ => sound accept ok)

end
end FormalProof4FHE.HasteBoots.HayatePublicResult
