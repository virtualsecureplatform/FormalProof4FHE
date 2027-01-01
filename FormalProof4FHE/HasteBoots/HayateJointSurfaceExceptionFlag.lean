module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionScan

@[expose] public section
/-! The recorder charges a short draw or a reciprocal exception at its actual challenge address. -/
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
variable {ds : List (Outer full)} {i j : Outer full} {u : DrawTape}

/-- A short tape, or a charged cancellation for two challenges at
adjacent positions in the encoded parent transcript. -/
def Flag (rows : List Row) (i : Outer full) :=
  ∃ u, (i,u) ∈ rows ∧ (HayateStops.short u ∨
    ∃ j v, (j,v) ∈ rows ∧ adjacent (outerKey full j) (outerKey full i) ∧
      HayateStops.stop (scalar v) u)

def Clear (w : World) (ds : List (Outer full)) :=
  ¬∃ i, Flag (entries w ds) i

theorem atEntry : (i,u) ∈ entries w ds ↔ i ∈ ds ∧ response full w i = u := by
  rw [entries,List.mem_map]
  constructor
  · rintro ⟨j,mem,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact ⟨_,mem,rfl⟩

theorem Clear.safe (ok : Clear w ds)
    (covered : ∀ x ∈ xs, ∃ i ∈ ds, outerKey full i = x) (n : ℕ) :
    HayateRustPairs.Safe w n xs := by
  constructor
  · intro j x _ found
    obtain ⟨i,mem,rfl⟩ := covered x (List.mem_of_getElem? found)
    exact ⟨rfl,fun bad => ok ⟨i,_,atEntry.mpr ⟨mem,rfl⟩,.inl bad⟩⟩
  intro t x y _ prior found pair bad
  obtain ⟨j,a,rfl⟩ := covered x (List.mem_of_getElem? prior)
  obtain ⟨i,b,rfl⟩ := covered y (List.mem_of_getElem? found)
  exact ok ⟨i,_,atEntry.mpr ⟨b,rfl⟩,.inr ⟨j,_,atEntry.mpr ⟨a,rfl⟩,pair,bad⟩⟩

theorem Flag.stopped (h : Flag (entries w ds) i) :
    HayateStops.stop
      (scalar (HayateByteReader.oracle (outerKey full)
        (HayateRequests.Reader.blank (response full w) i)
        (HayateByteReader.prior (outerKey full i)))) (response full w i) := by
  obtain ⟨u,mem,problem⟩ := h
  cases (atEntry.mp mem).2
  rcases problem with short|⟨j,v,before,pair,stop⟩
  · exact .inl short
  cases (atEntry.mp before).2
  rwa [HayateByteReader.previous (outerKey full) (response full w) pair]

/-- The recorder needs one challenge address and no digest entries
when the verifier encounters a sampling exception. -/
def stoppedReport (l : Circuit.Replay.Rotation k) (r : Circuit.Replay.Key k)
    (i : Outer full) : Report full l r :=
  ⟨fun _ => i,fun _ => i,0,0,[]⟩

theorem Flag.exposed (h : Flag (entries w ds) i) (cfg : Suite l r)
    (pk : HayateStatementWords.Key) (a : Setup) :
    After.exposed cfg pk a (table full w) (stoppedReport l r i) := by
  have pos : 0 < l.schedule.length := by
    rw [Circuit.Replay.Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate]
    omega
  refine ⟨ByteOracle.Xof.consistent w [],Nat.zero_le _,.inl (.inl ⟨⟨0,pos⟩,?_⟩)⟩
  have stop := h.stopped
  rw [ByteOracle.Xof.raw] at stop
  exact stop

end Audit

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
