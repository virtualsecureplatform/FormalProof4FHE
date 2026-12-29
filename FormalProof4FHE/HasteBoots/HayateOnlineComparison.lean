module
public import FormalProof4FHE.HasteBoots.HayatePublicPaths

@[expose] public section
/-!
# Equality of the two inspections on finished executions

The full inspection and the online comparison agree, including
on charged paths. In the regular case the full test already
determines all setup data compared by the online verifier.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnlineComparison

open HayatePreprocess (prepare)
open HayateOnline (Compared)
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

variable (d : Setup → Driver S) (steps : ℕ) (verify : State S → Prop)

local notation "tested" => check ver size small rot sw pre domain pk e fallback out
local notation "base" => HayateProfileResult.check size small rot sw pre domain ver pk e wire fallback out
local notation "pass" => (fun z : HayateArchive.State m (Option (Mode (State S))) =>
  finish verify (Prod.fst z))
local notation "drv" => verifier m prof d
local notation "budget" => (cost prof + steps)

local notation "mainRule" =>
  rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk))
local notation "keyRule" =>
  sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk))

variable (blind : rot.pub = HayatePackedCertificates.blind ver)
    (keys : sw.pub = HayatePackedCertificates.key ver) (limit : 1830 ≤ m)

variable (plan : charges (requests pre k prof) = bill v ++ bill w)
    (rotates : HayateOpeningHeader.From rot (rotation ver k small pk)
      (HayateOpeningHeader.main small))
    (switches : HayateOpeningHeader.From sw (switching ver k small pk)
      (HayateOpeningHeader.key small))

include limit in
theorem stored (world : World) (s : S) :
    let z := run m prof pk d world s steps
    pass z → HayatePreprocessed.read z.1 = some (prepare prof pk world) := by
  rw [HayatePublicStart.equal m prof pk d world s steps limit]
  exact HayatePreprocessed.snapshot prof pk d m world (HayatePublicStart.id prof world,s) steps
    limit verify

include limit plan rotates switches
theorem reverse (world : World) (s : S) :
    let z := run m prof pk d world s steps
    pass z → base z → tested z := by
  intro z ok success
  by_cases regular : flagged (bill v) (bill w) z.2
  · exact Or.inl regular
  by_cases free : Collision (cache z.2)
  · exact Or.inr (Or.inl free)
  obtain ⟨t,p,q,x,y,et,hp,_,head,_,_,_,wireEq,mainPage,both,connected,_,_,extra,receipts,_⟩ :=
    HayatePublicPaths.previous ver size small rot sw pre domain pk e fallback out d steps verify
      limit plan rotates switches world s regular free ok success
  have got := stored (m := m) (prof := prof) pk d steps verify limit world s ok
  have supplied := HayatePreprocessed.supplied got
  have named := (HayateOracleSetup.named both.repeats connected extra receipts).pinned
    (supplied.symm.trans wireEq)
  have same : Compared ver (prepare prof pk world) t x :=
    ⟨HayateKeyMatch.from_named ver t.main t.key named connected,named.primary,
      congrFun named.main 5,congrFun named.main 16,named.inner⟩
  have full := ((success.resolve_left regular).resolve_left free).1
  obtain ⟨sched,t',et',one,two⟩ := full
  have eq : t = t' := Option.some.inj (et.symm.trans et')
  subst t'
  refine Or.inr (Or.inr ⟨_,got,sched,mainPage.compared.2.1,t,p,x,et,hp,
    (HayateParentBytes.main_exact ..).mpr mainPage.bytes,head,same,?_,?_⟩)
  · exact ((HayateOnline.split HayateLookupRequests.main true mainRule (t.main,t.key)
      t.rotation _ z.2 domain 0).mp one).1
  exact ((HayateOnline.split HayateLookupRequests.key false keyRule (t.main,t.key)
    t.switching _ z.2 domain (bill v).length).mp two).1

include blind keys in
theorem equivalent (world : World) (s : S) :
    let z := run m prof pk d world s steps
    pass z → (tested z ↔ base z) :=
  fun ok => ⟨HayatePublicPaths.checked ver size small rot sw pre domain pk e fallback out
    d steps verify blind keys limit world s ok,
    reverse ver size small rot sw pre domain pk e fallback out d steps verify limit
      plan rotates switches world s ok⟩

end
end FormalProof4FHE.HasteBoots.HayateOnlineComparison
