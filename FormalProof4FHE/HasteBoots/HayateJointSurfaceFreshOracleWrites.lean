module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleRegions

@[expose] public section
/-! Confine foreign writes and the mutable transcript receivers in both rotation loops. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
open Parents (later preserves protectedDest localPointer readPart mutableAt)
open HayateRustUllbcEffects (Path follow)
open Loop.Wiring.Scratch (operation)
variable {back : Incoming} {target : Nat}
theorem foreign_shield (safe : Foreign lib) (outside : Parents.outside keep i j = true) :
    ImportAt lib i j false keep := by
  intro x m req ans y issued run
  obtain ⟨pre,held⟩ := Bool.and_eq_true_iff.mp outside
  obtain ⟨monitored,plain⟩ := Bool.and_eq_true_iff.mp pre
  have valid := safe _ _ _ _ _ _ _ monitored (by simpa using plain) issued run
  apply List.all_eq_true.mpr
  intro c active
  have legal := List.all_eq_true.mp valid c active
  unfold Parents.localWrite at legal
  split at legal <;> try contradiction
  rename_i d slot
  rw [allowedWrite,offShield,slot]
  simp only [Option.any_some,shield,Bool.not_eq_true']
  by_contra bad
  have no := List.all_eq_true.mp held d (by simpa using bad)
  simp [legal] at no

theorem guarded_parent (safe : Foreign lib) (clean : lib.cleanup = Parents.discard)
    (tr : Transition lib i j mem after) (loans : List Nat)
    (ok : (Parents.outside keep i j && guarded keep loans i j) = true)
    (live : j ∈ loans → LoansAt i j false keep mem) : Loop.Wiring.Kept keep mem after := by
  obtain ⟨outside,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨shield,code⟩ := Bool.and_eq_true_iff.mp rest
  apply Shielded.kept
  apply shield_transition tr (foreign_shield safe outside) clean _ shield
  rcases Bool.or_eq_true_iff.mp code with loan | empty
  · exact live (by simpa using loan)
  exact no_loans empty

theorem slot_loan (site : mutableAt i j = some [.arg n]) (move : carries i j n d = true)
    (separated : apart i j idx 2 2 d = true)
    (valueAt : ∀ m : Heap, readPart i j idx 2 d m = some (localPointer target))
    (free : target ∉ keep) : LoansAt i j false keep mem :=
  sent_loan (loc := .localSlot target) move site
    (fun _ b => b.set separated valueAt) (by simp [shield,free])

theorem prior_loan (before : Before lib i j origin mem)
    (safe : Foreign lib) (cert : uniqueFrom i back = true) (top : i < count)
    (steps : Parents.segment back (src :: pcs).reverse j src = true)
    (separated : apart i src idx 2 2 d = true)
    (valueAt : ∀ m : Heap, readPart i src idx 2 d m = some (localPointer target))
    (stable : Parents.later [d] i src = true)
    (tail : pcs.all (preserves [d] i) = true)
    (locals : (source i j).any (fun b => b.body.all (operation [d])) = true)
    (site : mutableAt i j = some [.arg n]) (moves : carries i j n d = true)
    (away : target ∉ keep) : LoansAt i j false keep mem := by
  obtain ⟨start,_,path⟩ := before.segment cert top steps
  obtain ⟨mid,first,rest⟩ := path.uncons
  obtain ⟨localEnd,body,exited⟩ := Parents.transfer first safe stable
  have carried := exited.trans (walk_kept rest safe tail)
  apply sent_loan (loc := .localSlot target) moves site _ (by simp [shield,away])
  intro _ current
  exact ((carried.trans (current.kept locals)).slot_eq List.mem_cons_self).trans
    (body.set separated valueAt)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
