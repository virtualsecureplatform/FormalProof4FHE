module
public import FormalProof4FHE.HasteBoots.HayatePublicMessages
public import FormalProof4FHE.HasteBoots.HayateTuplePair

@[expose] public section
/-!
# Checking the entire list of typed requests

In a completed execution the public request plan gives the
number of slots, labels, field types and sizes. Outside a
charged exception the recorded address at every slot supplies
the actual bytes and has enough valid candidates.
-/
namespace FormalProof4FHE.HasteBoots.HayateScheduleCheck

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

variable {m k : ℕ} {prof : Protocol16BlowupProfile} {pre : Bool} {S : Type}

def plan (prof : Protocol16BlowupProfile) (pre : Bool) (k : ℕ) :=
  (requests pre k prof).filterMap Entry.effective

def scheduled (prof : Protocol16BlowupProfile) (pre : Bool) (k : ℕ) (b : Book m) :=
  List.Forall₂ (fun d x => matchesDraw d (left m x)) (plan prof pre k) (calls b)

theorem count {a b : List Bool} {r : Book m}
    (cost : charges (requests pre k prof) = a ++ b) (h : scheduled prof pre k r) :
    (calls r).length = a.length + b.length := by
  rw [← List.length_append,← cost,charges,List.length_map]
  exact List.Forall₂.length_eq h |>.symm

theorem position {r : Book m} (h : scheduled prof pre k r)
    {i : ℕ} {d : Draw} {x : D m}
    (one : (plan prof pre k)[i]? = some d) (two : (calls r)[i]? = some x) :
    matchesDraw d (left m x) := by
  unfold scheduled at h
  generalize plan prof pre k = ds at h one
  generalize calls r = xs at h two
  induction h generalizing i with
  | nil => simp at one
  | cons hx _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at one two
      exact one ▸ two ▸ hx
    | succ i => exact ih one two

theorem result (v : HayateXofReader.Verifier m S) (w : World) (z : S) (steps : ℕ)
    {a b : List Bool} (cost : charges (requests pre k prof) = a ++ b)
    (small : k ≤ 1024) (h : scheduled prof pre k (HayateArchive.book v w z steps))
    (safe : ¬ flagged a b (HayateArchive.book v w z steps))
    {i : ℕ} {d : Draw} (one : (plan prof pre k)[i]? = some d) :
    let r := HayateArchive.book v w z steps
    ∃ x, (calls r)[i]? = some x ∧ matchesDraw d (left m x) ∧
      HayateIdentify.projection (left m x) = some (NativeTranscript.utf8 d.label,d.kind) ∧
      HayateReply.Available w (left m x) (table r x) := by
  let r := HayateArchive.book v w z steps
  have hi := (List.getElem?_eq_some_iff.mp one).choose
  have lt : i < (calls r).length := List.Forall₂.length_eq h ▸ hi
  let x := (calls r)[i]
  have e : (calls r)[i]? = some x := List.getElem?_eq_getElem lt
  have ok := position h one e
  have fit := HayateDrawSizes.plan prof pre k small d (List.mem_of_getElem? one)
  exact ⟨x,e,ok,HayateIdentify.decoded fit ok,
    HayateReply.active w v z steps a b safe ⟨i,(count cost h) ▸ lt,e⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateScheduleCheck
