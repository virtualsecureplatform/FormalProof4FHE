module
public import FormalProof4FHE.HasteBoots.HayateProfileResult
public import FormalProof4FHE.HasteBoots.HayateSetupEvidence

@[expose] public section
/-!
# Specialization to setup bytes fixed before execution

Use a constant wire when the application has a fixed public setup.
An accepted regular run must use its identifier at initialization,
both lists of key commitments in their original positions, and the
17 and 6 matrix contexts on the two parent payloads.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixedProfile

open HayateProfileResult (trusted Guarantee check)
open HayateSetupBytes (expected Setup)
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
    (fallback : Claim k) (out : Packet S P P' prof r k)

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ}
    (driver : Driver S) (p : Circuit m l B) (steps q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → Digest × S) (verify : S → Prop)


variable (id : Digest) (s : Setup)

def fixed (_ : S) := expected id s

theorem supplied {mode : Option (Mode S)} {t : HayateOnce.Proof P P' prof r k}
    (h : (output fallback out mode).2 = some t) :
    trusted (fixed id s) mode = expected id s := by
  rcases mode with _|(_|_) <;> first | rfl | contradiction

local notation "tested" => check size small rot sw pre domain ver pk e (fixed id s) fallback out

theorem observed (h : Guarantee size small rot sw pre domain ver pk e (fixed id s)
    fallback out driver p steps q init verify) (world : World) (input : Digest × S) :
    let vfy := verifier m driver
    let base := HayateCommandRun.begin app input
    let z := HayateArchive.result vfy world base steps
    let value := output fallback out z.1
    ¬ flagged (bill v) (bill w) z.2 → ¬ Collision (cache z.2) →
    finish verify z.1 → tested z →
    input.1 = id ∧ ∃ t x y, value.2 = some t ∧
      Seen ver prof id z.2 domain 0 (bill v) small x (fun _ => True) ∧
      Seen ver prof id z.2 domain (bill v).length (bill w) small x
        (fun u => HayateParentBytes.readKey ver k small (HayatePayload.parent u) = some y) ∧
      HayateSetupEvidence.Bound (HayateDigestLog.asked vfy world base steps) prof id s
        x y t.main t.key ∧
      HayateFrameCheck.accept x y (fun i => (value.1.statement.inputs i,value.1.outputs i)) =
        true := by
  intro vfy base z value regular free pass ok
  obtain ⟨t,_,_,x,y,et,_,_,_,_,first,second,wire,_,both,roots,_,_,extra,receipts,_⟩ :=
    h.evidence world input regular free pass ok
  rw [supplied fallback out id s et] at wire
  obtain ⟨eq,bound⟩ := HayateSetupEvidence.bound wire both.repeats roots extra receipts
  refine ⟨eq.symm,t,x,y,et,?_,?_,bound,HayateStatementEvidence.inputs _ _ _ _ both⟩
  · rw [eq]; exact first
  rw [eq]
  exact second

end
end FormalProof4FHE.HasteBoots.HayateFixedProfile
