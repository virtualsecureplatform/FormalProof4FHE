module
public import FormalProof4FHE.HasteBoots.HayateSetupDriver

@[expose] public section
/-!
# Evidence with the computed public setup

Instantiate any of the four profile theorems with the eight-call
prefix. On a regular inspected acceptance the application-supplied
keys occur at the correct offsets. The profile, both frames and
both authentication contexts come from this run's own oracle.
-/
namespace FormalProof4FHE.HasteBoots.HayateSetupResult

open HayateProfileResult (trusted Guarantee check)
open HayateSetupDriver (driver wire actual load)
open HayateOracleSetup (Answers Keys compute Named)
open HayatePrefetch (Store)
open HayateStatementPages (Seen)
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

variable (ver : Version) (pk : Key) (e : ℕ)
    (fallback : Claim k) (out : Packet (Store S) P P' prof r k)

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ}
    (d : Answers → Driver S) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → Digest × S) (verify : Store S → Prop)


variable (roots : Keys) (limit : 1830 ≤ m)

local notation "tested" => check size small rot sw pre domain ver pk e (wire roots) fallback out

include limit
theorem observed (h : Guarantee size small rot sw pre domain ver pk e (wire roots)
    fallback out (driver prof d) p (8+steps) q (HayateSetupDriver.init init) verify)
    (world : World) (input : Digest × S) :
    let z := actual prof d m world input steps
    let value := output fallback out z.1
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) →
    finish verify z.1 → tested z →
    input.1 = (compute world prof).profile ∧ ∃ t x y, value.2 = some t ∧
      Seen ver prof input.1 z.2 domain 0 (bill v) small x (fun _ => True) ∧
      Seen ver prof input.1 z.2 domain (bill v).length (bill w) small x
        (fun u => HayateParentBytes.readKey ver k small (HayatePayload.parent u) = some y) ∧
      Named (compute world prof) roots input.1 x y t.main t.key ∧
      HayateFrameCheck.accept x y (fun i => (value.1.statement.inputs i,value.1.outputs i)) =
        true := by
  intro z value regular free pass ok
  obtain ⟨t,_,_,x,y,et,_,_,_,_,first,second,eq,_,both,connected,_,_,extra,receipts,_⟩ :=
    h.evidence world (load input) regular free pass ok
  have named := HayateOracleSetup.named both.repeats connected extra receipts
  have supplied := HayateSetupDriver.supplied prof d m world input steps limit roots verify pass
  exact ⟨named.profile,t,x,y,et,first,second,named.pinned (supplied.symm.trans eq),
    HayateStatementEvidence.inputs _ _ _ _ both⟩

end
end FormalProof4FHE.HasteBoots.HayateSetupResult
