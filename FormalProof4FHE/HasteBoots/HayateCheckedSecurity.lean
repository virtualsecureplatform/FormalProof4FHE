module
public import FormalProof4FHE.HasteBoots.HayateDecodedCheck

@[expose] public section
/-!
# Security under public comparisons and a typed schedule check

The comparison checks the actual messages of the submitted
packet. Its acceptance implies the reference predicate, with
no additional calls to the oracle.
-/
namespace FormalProof4FHE.HasteBoots.HayateDecodedCheck

open InputIndexedOracle (Input World)
open HayateProfiles (Tape)
open HayateByteDomain (D left)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage mainBill keyBill)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateParcel (Parcel)
open HayatePublication (Policy valid Index)
open HayateHistory (Page read)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents Decoder sent policy scheme)
open HayateDrawPlan (Draw Entry requests)
open HayateDrawCharges (charges)
open HayateTypedInput (matchesDraw)
open HayateExecution (bill)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateArchive (State Book calls table cache ids tapes flagged)
open HayateNative (Batch Fused Prefixed Switching)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

open HayateFull (Integrity probability)
open HayateFullEvents (event restrict mono)
open HayateXofReader (Verifier)
open HayateFinitePath (Reads)
open HayateClean (Work)
open HayateByteDomain (X)
open HayateLong (Circuit)
open HayateCommands (Driver)
open HayateCommandSecurity (output)
open HayateReference (machine start claim finish)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)

section Restriction
variable {m l k : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier m S) (steps : ℕ) (p : Circuit m l B) (q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)
    (ready : Reads v steps init verify) (c : S → Claim k)
    (first second : S → Prop) (cover : ∀ z, first z → second z)

include ready cover

theorem stricter (bad : Claim k → Prop) :
    probability v steps p q init (fun z => verify z ∧ first z) c bad ≤
      probability v steps p q init (fun z => verify z ∧ second z) c bad := by
  change event v steps p q init (fun z => verify z ∧ first z) (fun z => bad (c z)) ≤
    event v steps p q init (fun z => verify z ∧ second z) (fun z => bad (c z))
  rw [← restrict,← restrict]
  exact mono _ _ _ _ _ _ ready fun _ _ _ h => ⟨cover _ h.1,h.2⟩

theorem secured (h : Integrity v steps p q init (fun z => verify z ∧ second z) c) :
    Integrity v steps p q init (fun z => verify z ∧ first z) c :=
  ⟨(stricter _ _ _ _ _ _ ready _ _ _ cover _).trans h.1,
   (stricter _ _ _ _ _ _ ready _ _ _ cover _).trans h.2⟩

end Restriction

variable {m k r : ℕ} {S P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Update cert} {u' : Update cert'}
    {a : Early v} {b : Late v} {a' : Early w} {b' : Late w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (first : Fields u a b) (second : Fields u' a' b')
    (rot : Decoder (HayatePublicMessages.main prof size small) first)
    (sw : Decoder (HayatePublicMessages.key prof size small) second)
    (pre : Bool) (domain : 34 ≤ m) (out : Packet S P P' prof r k)

variable {B : Type} [Fintype B] [DecidableEq B] {l : ℕ} (mch : Verifier m S)
    (steps : ℕ) (p : Circuit m l B) (q : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)
    (ready : Reads (HayateArchive.capture mch) steps (HayateArchive.boot init) (fun z => verify z.1))
    (c : State m S → Claim k)

include ready in
theorem direct (jobs : j+1 ≤ 18) (ht : n+1 ≤ 31) (jobs' : j'+1 ≤ 18) (ht' : n'+1 ≤ 31)
    (cost : charges (requests pre k prof) = bill v ++ bill w)
    (bound : Integrity (HayateArchive.capture mch) steps p q (HayateArchive.boot init)
      (HayateInspection.accept size small (policy _ first jobs ht rot)
        (policy _ second jobs' ht' sw) domain out verify) c) :
    Integrity (HayateArchive.capture mch) steps p q (HayateArchive.boot init)
      (accept size small first second rot sw pre domain out verify) c :=
  secured _ _ _ _ _ _ ready c _ _
    (covers size small first second rot sw pre domain out jobs ht jobs' ht' cost) bound

end
end FormalProof4FHE.HasteBoots.HayateDecodedCheck
