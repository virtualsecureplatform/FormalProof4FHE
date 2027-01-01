module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDocumentResult
public import FormalProof4FHE.HasteBoots.HayateRustPairs

@[expose] public section
/-! Read the same ordinary challenge rows from the shared byte world to test the charged sampling exceptions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open HayateRustCalls (Value)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof (Long Output risk oracle)
open ByteOracle.Xof.Deferred.Packed (Suite wrong)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {L n k : ℕ} {α S D E R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {key : Setup → HayateStatementWords.Key} {obj : Setup → Bool → Value α}
    {program : Setup → Output L R → Drivers L α D E}
open ByteOracle.Xof.Deferred.Packed
open Submission (full full_limit)
open ByteOracle.Xof (Event table)
open Inventory (Labels derive load)
open Wire.Replay.Single.Xof (hash)
open Filter
variable {event : Event full R} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

open Wire (Bytes)
open ByteOracle (Outer on_outer)
open ByteOracle renaming outer → outerKey
open ByteOracle.Xof (response)
open HayateCallList (effective)
open HayateFramed (adjacent)
open HayateProfiles renaming Tape → DrawTape
open HayateQuantumFold (scalar)
open HayateRustAccess (page)
open HayateWide (Reads)
variable {xs ys : List Bytes} {x y : Bytes} {log : CallLog α}


namespace Audit

abbrev Row := Outer full × DrawTape

def code (x : Bytes) : Option (Outer full) :=
  if h : ∃ i, outerKey full i = x then some h.choose else none

def indices (xs : List Bytes) := (effective xs).filterMap code

def entries (w : World) (ds : List (Outer full)) : List Row :=
  ds.map fun i => (i,response full w i)

def read : List (Outer full) → Program full (List Row)
  | [] => Program.done []
  | i :: ds => fun n extra =>
    .ask (.inl (.inr i)) fun v =>
      (read ds n extra).bind fun tail => .done ((i,Experiment.shorten v) :: tail)

theorem read_ok (w : World) (ds : List (Outer full)) :
    (read ds).Gives w (entries w ds) ds.length := by
  induction ds with
  | nil => exact Eventually.of_forall fun _ => ⟨rfl,le_rfl⟩
  | cons i ds ih =>
    filter_upwards [ih] with n h
    have eq : Experiment.shorten (table full w (.inl (.inr i))) = response full w i :=
      ByteOracle.Xof.circuit w i
    simp only [Program.eval,read,Reads.result,Reads.cost,Reads.result_bind,Reads.cost_bind,
      eq,List.length_cons,add_zero]
    refine ⟨?_,Nat.succ_le_succ h.2⟩
    have hx := h.1
    rw [Program.eval] at hx
    rw [hx]
    rfl

theorem member {i : Outer full} : i ∈ indices xs ↔ outerKey full i ∈ effective xs := by
  rw [indices,List.mem_filterMap]
  constructor
  · rintro ⟨key,mem,h⟩
    unfold code at h
    split at h
    next ok =>
      cases Option.some.inj h
      rwa [ok.choose_spec]
    contradiction
  · intro mem
    have ok : ∃ j, outerKey full j = outerKey full i := ⟨i,rfl⟩
    exact ⟨_,mem,by rw [code,dite_eq_left ok,(outerKey full).injective ok.choose_spec]⟩

theorem length : (indices xs).length ≤ (effective xs).length :=
  List.length_filterMap_le _ _

end Audit

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
