module
public import FormalProof4FHE.HasteBoots.HayatePublicResult
public import FormalProof4FHE.HasteBoots.HayatePublicTrace

@[expose] public section
/-!
# Using the online checks without exceptional shortcuts

A verifier may always require the setup comparison and the sampled
openings. It need not test for collisions or sampler exceptions.
For transfer to a different decision, inclusion need only be shown
on regular paths. All evidence refers to the same public-key setup.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicInspection

open HayatePublicResult (Guarantee)
open HayatePreprocess (prepare)
open HayateStatementPages (Seen)
open HayateOracleSetup (Named)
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


def ready (z : HayateArchive.State m (Option (Mode (State S)))) :=
  ∃ setup, HayatePreprocessed.read z.1 = some setup ∧
    HayateOnlineGuard.ready ver size small rot sw pre domain (output fallback out) pk e z setup

local notation "required" => ready ver size small rot sw pre domain pk e fallback out

theorem regular (z : HayateArchive.State m (Option (Mode (State S))))
    (usual : ¬ flagged (bill v) (bill w) z.2) (free : ¬ Collision (cache z.2)) :
    tested z ↔ required z :=
  ⟨fun ok => (ok.resolve_left usual).resolve_left free,fun h => Or.inr (Or.inr h)⟩

variable (h : Guarantee ver size small rot sw pre domain pk e fallback out d p steps q init verify)
include h

theorem strict :
    Integrity (capture drv) budget p q (boot initial)
      (fun z => pass z ∧ required z) (claim fallback out) :=
  HayateCheckedPaths.transfer (capture drv) budget p q (boot initial) pass
    (HayateDriverHistory.recorded _ _ _ _ (HayatePublicStart.reads m prof pk d steps init verify))
    (claim fallback out) required tested (fun _ _ _ a => Or.inr (Or.inr a)) h.inspected

theorem transfer (cover : ∀ world input,
    let z := run m prof pk d world (init input) steps
    pass z → ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → required z) :
    Integrity drv budget p q initial (finish verify) (report fallback out) := by
  apply h.ordinary
  intro world input z ok
  by_cases usual : flagged (bill v) (bill w) z.2
  · exact Or.inl usual
  by_cases free : Collision (cache z.2)
  · exact Or.inr (Or.inl free)
  exact Or.inr (Or.inr (cover world input ok usual free))

theorem observed (limit : 1830 ≤ m) (world : World) (s : S) :
    let z := run m prof pk d world s steps
    let value := output fallback out z.1
    let prepared := prepare prof pk world
    let id := prepared.1.profile
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) → pass z → tested z →
    HayatePreprocessed.read z.1 = some prepared ∧
    HayateHashProgram.Loaded world (HayatePreprocess.program prof pk)
      (HayateDigestLog.asked drv world (start prof pk s) (cost prof)) ∧
    ∃ t x y, value.2 = some t ∧
      Seen ver prof id z.2 domain 0 (bill v) small x (fun _ => True) ∧
      Seen ver prof id z.2 domain (bill v).length (bill w) small x
        (fun u => HayateParentBytes.readKey ver k small (HayatePayload.parent u) = some y) ∧
      Named prepared.1 prepared.2 id x y t.main t.key ∧
      value.1.statement.key = pk ∧
      HayateFrameCheck.accept x y (fun i => (value.1.statement.inputs i,value.1.outputs i)) =
        true := by
  intro z value prepared id usual free ok valid
  obtain ⟨t,_,_,x,y,et,_,_,_,_,first,second,wireEq,mainPage,both,connected,_,_,extra,receipts,_⟩ :=
    h.evidence world s usual free ok valid
  have named := HayateOracleSetup.named both.repeats connected extra receipts
  have stored := HayateOnlineComparison.stored (m := m) (prof := prof) pk d steps verify limit world s ok
  have supplied := HayatePreprocessed.supplied stored
  exact ⟨stored,HayatePublicTrace.loaded m prof pk d world s limit,t,x,y,et,first,second,
    named.pinned (supplied.symm.trans wireEq),mainPage.compared.2.1,
    HayateStatementEvidence.inputs _ _ _ _ both⟩

end
end FormalProof4FHE.HasteBoots.HayatePublicInspection
