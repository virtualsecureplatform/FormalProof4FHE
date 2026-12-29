module
public import FormalProof4FHE.HasteBoots.HayatePublicInspection
public import FormalProof4FHE.HasteBoots.HayateProofGuard
public import FormalProof4FHE.HasteBoots.HayateSuffixCapture

@[expose] public section
/-!
# Security with no preprocessing log at decision time

Only the setup output and the subsequent proof record are used
by the online inspection. We use the full log in the proof of
the bound. This charges collisions across phases even though the
online inspection never needs to decide whether one occurred.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofOnly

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
open HayateOnlineGrowth (Keeps)
open HayatePublicResult (Guarantee)
open HayateSuffixCapture (record trim)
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

local notation "ready" => HayatePublicInspection.ready ver size small rot sw pre domain pk e fallback out
local notation "keep" => record drv (cost prof)
local notation "after" => trim (cost prof)

/-- Coverage in the soundness comparison. The two exceptions are
already included in the error estimate. A verifier can always
require the strict online checks on these executions as well. -/
def covered (z : HayateArchive.State m (Option (Mode (State S)))) :=
  flagged (bill v) (bill w) z.2 ∨ Collision (cache z.2) ∨ ready z

local notation "allow" => covered ver size small rot sw pre domain pk e fallback out

theorem missing (z : HayateArchive.State m (Option (Mode (State S)))) :
    ¬ allow z ↔ ¬ flagged (bill v) (bill w) z.2 ∧ ¬ Collision (cache z.2) ∧ ¬ ready z := by
  simp only [covered,not_or]

theorem exceptions {shorter full : HayateArchive.Book m}
    (part : HayateProofBook.Part shorter full) (a b : List Bool) :
    (flagged a b shorter ↔ flagged a b full) ∧
    (Collision (cache shorter) → Collision (cache full)) := by
  constructor
  · unfold flagged
    rw [part.names,part.answers]
  rintro ⟨x,y,d,ne,hx,hy⟩
  exact ⟨x,y,d,ne,part.hashes x d hx,part.hashes y d hy⟩

variable (grow : Keeps rot) (more : Keeps sw) (limit : 1830 ≤ m)
include grow more limit

theorem restore (world : World) (s : S) :
    let z := run m prof pk d world s steps
    ready (after z) → tested z := by
  intro z ok
  by_cases bad : Collision (cache z.2)
  · exact Or.inr (Or.inl bad)
  have part := HayateProofBook.suffix prof pk d world s limit steps
  obtain ⟨setup,read,yes⟩ := ok
  refine Or.inr (Or.inr ⟨setup,read,?_⟩)
  exact HayateProofGuard.restore ver size small rot sw pre domain (output fallback out)
    pk e grow more part bad z.1 setup yes

theorem includeExceptions (world : World) (s : S) :
    let z := run m prof pk d world s steps
    allow (after z) → tested z := by
  have part := HayateProofBook.suffix prof pk d world s limit steps
  have both := exceptions part (bill v) (bill w)
  rintro z (fault|clash|yes)
  · exact Or.inl (both.1.mp fault)
  · exact Or.inr (Or.inl (both.2 clash))
  exact restore ver size small rot sw pre domain pk e fallback out d steps
    grow more limit world s yes

variable (h : Guarantee ver size small rot sw pre domain pk e fallback out d p steps q init verify)
include h

theorem inspected :
    Integrity (capture drv) budget p q (boot initial)
      (fun z => pass z ∧ allow (after z)) (claim fallback out) := by
  refine HayateCheckedPaths.transfer (capture drv) budget p q (boot initial) pass
    (HayateDriverHistory.recorded _ _ _ _ (HayatePublicStart.reads m prof pk d steps init verify))
    (claim fallback out) (allow ∘ after) tested ?_ h.inspected
  intro world input z _
  exact includeExceptions ver size small rot sw pre domain pk e fallback out d steps
    grow more limit world (init input)

theorem guarded :
    Integrity (capture drv) budget p q (boot initial)
      (fun z => pass z ∧ ready (after z)) (claim fallback out) := by
  refine HayateCheckedPaths.transfer (capture drv) budget p q (boot initial) pass
    (HayateDriverHistory.recorded _ _ _ _ (HayatePublicStart.reads m prof pk d steps init verify))
    (claim fallback out) (ready ∘ after) tested ?_ h.inspected
  intro world input z _
  exact restore ver size small rot sw pre domain pk e fallback out d steps grow more limit
    world (init input)

theorem integrity :
    Integrity keep budget p q (boot initial)
      (fun z => pass z ∧ ready z) (claim fallback out) := by
  have count (world : World) (input : Work (D m) (HayateByteDomain.X m) B) :
      (HayateArchive.book drv world (initial input) (cost prof)).length = cost prof :=
    HayatePublicTrace.count m prof pk d world (init input) limit
  have eq := HayateSuffixCapture.mass drv (cost prof) steps p q initial
    (fun z => pass z ∧ ready z) (report fallback out)
  have yes := guarded ver size small rot sw pre domain pk e fallback out d p steps q init verify
    grow more limit h
  exact ⟨(eq HayateSecurity.fails count).le.trans yes.1,
    (eq (fun c => HayateExtractor.recover c = none) count).le.trans yes.2⟩

theorem transfer (covered : Holds keep budget (boot initial) pass ready) :
    Integrity drv budget p q initial (finish verify) (report fallback out) := by
  apply h.ordinary
  intro world input z accepted
  apply restore ver size small rot sw pre domain pk e fallback out d steps grow more limit
    world (init input)
  have eq := HayateSuffixCapture.erase drv (cost prof) world (start prof pk (init input)) steps
    (HayatePublicTrace.count m prof pk d world (init input) limit)
  unfold HayateSuffixCapture.result at eq
  have ok := covered world input
  dsimp only [boot,Function.comp_apply] at ok
  rw [eq] at ok
  exact ok accepted

end
end FormalProof4FHE.HasteBoots.HayateProofOnly
