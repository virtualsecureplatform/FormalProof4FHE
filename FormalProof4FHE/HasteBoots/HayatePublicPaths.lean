module
public import FormalProof4FHE.HasteBoots.HayatePublicStart

@[expose] public section
/-!
# Inspection on a transcript initialized from a public key

The previous inspection is implied on the actual run, including
the six parameter lookups and both sets of full public columns.
The record returned as evidence refers to the actual requests.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicPaths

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

variable {B : Type} (d : Setup → Driver S) (steps : ℕ)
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

include blind keys limit

theorem checked (world : World) (s : S) :
    let z := run m prof pk d world s steps
    pass z → tested z → base z := by
  rw [HayatePublicStart.equal m prof pk d world s steps limit]
  exact HayateOnlineResult.checked ver size small rot sw pre domain pk e fallback out d steps
    verify blind keys limit world (HayatePublicStart.id prof world,s)

omit blind keys in
theorem previous (plan : charges (requests pre k prof) = bill v ++ bill w)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small)) (world : World) (s : S) :
    let z := run m prof pk d world s steps
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → pass z → base z →
    Confirmed small domain (output fallback out) ver pk (trusted wire) z
      (HayatePublicStart.id prof world)
      (HayateDigestLog.asked drv world (start prof pk s) budget) v w := by
  intro z regular free ok valid
  refine (HayateProfileRun.receipts (v := v) (w := w) small domain (output fallback out) ver pk
    (trusted wire) z drv world (start prof pk s) budget rfl).mp ?_
  let input := load prof pk (HayatePublicStart.id prof world,s)
  have eq : z = actual prof pk d m world (HayatePublicStart.id prof world,s) steps :=
    HayatePublicStart.equal m prof pk d world s steps limit
  have done := ok
  rw [eq] at done free
  unfold actual at done
  rw [HayateArchive.value] at done
  refine HayateProfileGuard.checked size small rot sw pre domain (output fallback out)
    ver pk e (trusted wire) z plan rotates switches ?_ ?_ regular ?_ valid
  · rw [eq]
    exact HayateBookOrigin.commanded (driver prof d) world input budget verify done free
  · rw [eq]
    exact HayateBookOrder.commands (driver prof d) app HayateProfileBytes.fits
      HayateProfileBytes.distinct world input budget verify done free
  rwa [eq]

theorem evidence (plan : charges (requests pre k prof) = bill v ++ bill w)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small)) (world : World) (s : S) :
    let z := run m prof pk d world s steps
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → pass z → tested z →
    Confirmed small domain (output fallback out) ver pk (trusted wire) z
      (HayatePublicStart.id prof world)
      (HayateDigestLog.asked drv world (start prof pk s) budget) v w := by
  intro z regular free ok test
  exact previous ver size small rot sw pre domain pk e fallback out d steps verify limit
    plan rotates switches world s regular free ok
    (checked ver size small rot sw pre domain pk e fallback out d steps verify
      blind keys limit world s ok test)

theorem cover (height : n+1 ≤ 31) (height' : n'+1 ≤ 31)
    (plan : charges (requests pre k prof) = bill v ++ bill w)
    (front : Sufficient HayateLookupRequests.main true mainRule)
    (back : Sufficient HayateLookupRequests.key false keyRule) :
    Holds (capture drv) budget (boot initial) pass (fun z => tested z →
      HayateInspection.included size small
        (policy (HayatePublicMessages.main prof size small) first (by decide) height
          (mainRule).parse)
        (policy (HayatePublicMessages.key prof size small) second (by decide) height'
          (keyRule).parse) domain
        (packet ver (output fallback out)) z) := by
  intro world input z ok test
  have valid := checked ver size small rot sw pre domain pk e fallback out d steps verify
    blind keys limit world (init input) ok test
  have full := HayateProfileGuard.covered size small rot sw pre domain (output fallback out)
    ver pk e (trusted wire) z valid
  have claims := HayateLeafCheck.covers size small mainRule keyRule pre domain
    (packet ver (output fallback out)) front back z full
  have parsed := HayateClaimCheck.covers size small mainRule keyRule pre domain
    (packet ver (output fallback out)) z claims
  exact HayateDecodedCheck.covers size small first second (mainRule).parse (keyRule).parse pre domain
    (packet ver (output fallback out)) (by decide) height (by decide) height' plan z parsed

end
end FormalProof4FHE.HasteBoots.HayatePublicPaths
