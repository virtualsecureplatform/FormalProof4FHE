module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafSites

@[expose] public section
/-!
# Relate raw loop exits to the register comparisons and result tags
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafTests

open HayateRustSource
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcPhases (instructions phases)
open HayateRustUllbcConditions (source)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCall (Service)
open HayateRustUllbcDriver (Next)
open HayateRustUllbcCapture (Write collect)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcExit (Dispose leave asserted)
open HayateRustUllbcGuardTail (reading)
open HayateRustUllbcSlotEffects (instruction)
open HayateRustUllbcLeafSlots (method)
open HayateRustUllbcLeafLayout (raw Layout)
open HayateRustUllbcLeafRoute (Row observed)
open HayateRustMir (Register)
open HayateRustUllbcHeap (Datum)
open HayateRustUllbcBranchReads (Agrees read_slot return_tag)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcLeafRoute (route next)
open HayateRustUllbcLeafCounts (unitFlow)
open HayateRustUllbcLeafJoin (rowFlow)
open HayateRustUllbcCapture (Segment capture captured)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {bb : BasicBlock} {j k d : Nat} {S : Type} {lib : Service}
    {base mem post last out : Heap} {cleanup : Dispose} {pc : Option Nat} {xs : List Write}
    {r : Next S} {l : Layout} {rs : List Row}
variable {tags reg : Register} {n : Nat} {row : List Datum} {seg : Segment}
/-- Each condition used by the projected loop. The loop branch is
    taken exactly when there is a further private call. -/
def Required (rs : List Row) (j : Nat) (reg tags : Register) : Prop :=
  match j with
  | 6 => tags 15 = 0
  | 23 => tags 24 = if rs.isEmpty then 0 else 1
  | 30 => tags 38 = 0
  | 31 => tags 61 = 0
  | 33 => reg 50 = 1
  | 29 => tags 0 = 0
  | _ => True

theorem count_read (load : mem (.localSlot 8) = unitFlow)
    (ran : collect lib (phases method (raw 6)) mem = some (xs,last)) :
    beforeExit method (raw 6) last (.localSlot 15) = .bits 0 := by
  rw [← overwrite load] at ran
  have h := congrArg (fun z => z.map fun p => beforeExit method (raw 6) p.2 (.localSlot 15)) ran
  exact (Option.some.inj h).symm

theorem join_read (load : mem (.localSlot 29) = rowFlow row)
    (ran : collect lib (phases method (raw 30)) mem = some (xs,last)) :
    beforeExit method (raw 30) last (.localSlot 38) = .bits 0 := by
  rw [← overwrite load] at ran
  have h := congrArg (fun z => z.map fun p => beforeExit method (raw 30) p.2 (.localSlot 38)) ran
  exact (Option.some.inj h).symm

theorem payload_read (load : mem (.localSlot 29) = rowFlow row)
    (ran : collect lib (phases method (raw 31)) mem = some (xs,last)) :
    beforeExit method (raw 31) last (.localSlot 61) = .bits 0 := by
  rw [← overwrite load] at ran
  have h := congrArg (fun z => z.map fun p => beforeExit method (raw 31) p.2 (.localSlot 61)) ran
  exact (Option.some.inj h).symm

theorem matches_slot (load : mem (.localSlot d) = .bits n) (tag : tags d = n) :
    ∀ i m, some d = some i → mem (.localSlot i) = .bits m → tags i = m := by
  rintro i m eq got
  cases eq
  exact tag.trans (Datum.bits.inj (load.symm.trans got))

theorem located (hit : source method bb.number = some bb) (live : bb.number ∈ route) :
    bb = raw 0 ∨
    bb = raw 2 ∨
    bb = raw 4 ∨
    bb = raw 6 ∨
    bb = raw 7 ∨
    bb = raw 11 ∨
    bb = raw 15 ∨
    bb = raw 17 ∨
    bb = raw 20 ∨
    bb = raw 23 ∨
    bb = raw 25 ∨
    bb = raw 28 ∨
    bb = raw 30 ∨
    bb = raw 31 ∨
    bb = raw 33 ∨
    bb = raw 36 ∨
    bb = raw 38 ∨
    bb = raw 40 ∨
    bb = raw 41 ∨
    bb = raw 42 ∨
    bb = raw 26 ∨
    bb = raw 29 := by
  have h := List.mem_map_of_mem (f := source method) live
  rw [hit] at h
  have eq : route.map (source method) =
      [raw 0,raw 2,raw 4,raw 6,raw 7,raw 11,raw 15,raw 17,raw 20,raw 23,raw 25,raw 28,
        raw 30,raw 31,raw 33,raw 36,raw 38,raw 40,raw 41,raw 42,raw 26,raw 29].map some := rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h
theorem agree (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (seen : observed base l rs bb.number mem r)
    (ran : capture lib cleanup method bb mem = some seg)
    (target : seg.next = next rs bb.number)
    (ready : Required rs bb.number reg tags) :
    Agrees method (beforeExit method bb seg.last) reg tags bb.exit := by
  obtain ⟨collected,go⟩ := captured ran
  rcases located hit live with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try trivial
  · exact matches_slot (count_read seen collected) (tags := tags) ready
  · have e : (raw 23).exit = .bool (.move (.slot 24 2098)) 25 26 := rfl
    rw [e] at go
    rcases HayateRustUllbcExit.branch go with ⟨read,pc⟩|⟨read,pc⟩
    · cases rs with
      | nil => exact matches_slot (read_slot (d := 24) rfl read) (tags := tags) ready
      | cons => exact (show (26 : Nat) ≠ 25 by decide) (Option.some.inj (pc.symm.trans target)) |>.elim
    cases rs with
    | nil => exact (show (25 : Nat) ≠ 26 by decide) (Option.some.inj (pc.symm.trans target)) |>.elim
    | cons => exact matches_slot (read_slot (d := 24) rfl read) (tags := tags) ready
  · obtain ⟨row,ok⟩ := seen
    exact matches_slot (join_read ok collected) (tags := tags) ready
  · obtain ⟨row,ok⟩ := seen
    exact matches_slot (payload_read ok collected) (tags := tags) ready
  · have e : (raw 33).exit = .check (.move (.slot 50 2098)) true
        (.bounds (.move (.slot 54 827)) (.copy (.slot 53 827))) 36 22 := rfl
    rw [e] at go
    exact matches_slot (read_slot (d := 50) rfl (asserted go).2) (tags := reg) ready
  intro _ n value
  have got : (beforeExit method (raw 29) seg.last (.localSlot 0)).tag = some 0 :=
    return_tag (cleanup := cleanup) (pc := seg.next) (out := seg.out) go
  exact Eq.trans (show tags 0 = 0 from ready) (Option.some.inj (got.symm.trans value))
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafTests
