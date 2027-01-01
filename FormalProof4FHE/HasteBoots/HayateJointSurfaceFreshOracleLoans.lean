module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleWrites

@[expose] public section
/-! Check all nine mutable receiver sites in the two batch rotation paths. -/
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
set_option maxHeartbeats 16000000 in
theorem batch_closure_free (first : 368 ∉ keep) (second : 145 ∉ keep) :
    LoansAt 6 267 false keep mem := by
  intro loans hit mid taken values prep p member
  have actual : loans = [.arg 3,.field (.deref (.arg 3)) (.adt 211 none) 0] :=
    Option.some.inj hit.symm
  subst loans
  have direct : mid (.localSlot 366) = localPointer 368 :=
    prep.body.set (idx := 40) (len := 2) rfl (fun _ => rfl)
  have captured : mid (.localSlot 368) =
      .data 211 none [localPointer 145,localPointer 68] :=
    prep.body.set (idx := 34) (len := 4) rfl (fun _ => rfl)
  have cell := ((prep.hold [368] rfl).slot_eq (by decide)).trans captured
  have arg := (prep.argument 3 366 rfl).trans (congrArg some direct)
  rcases List.mem_cons.mp member with rfl | tail
  · rw [allowedLoan,follow,arg]
    change (!keep.contains 368) = true
    simp [first]
  cases List.mem_singleton.mp tail
  simp only [allowedLoan,follow,arg,localPointer,Datum.present,Datum.target,Addr.load,
    cell,Option.bind_eq_bind,Option.bind_some]
  change (!keep.contains 145) = true
  simp [second]

theorem batch_closure_columns : LoansAt 6 267 false [171] mem :=
  batch_closure_free (by decide) (by decide)

set_option maxHeartbeats 30000000 in
theorem batch_free_loans (closure : 368 ∉ keep) (receiver : 145 ∉ keep)
    (safe : Foreign lib) (before : Before lib 6 j origin mem)
    (pc : j ∈ ScheduleSite.fused.columnLoans) : LoansAt 6 j false keep mem := by
  simp [ScheduleSite.columnLoans] at pc
  rcases pc with rfl | rfl | rfl | rfl
  · exact slot_loan (d := 183) (idx := 5) (n := 0) (target := 145)
      rfl rfl rfl (fun _ => rfl) receiver
  · exact prior_loan (src := 196) (pcs := []) (d := 296) (idx := 9) (n := 0)
      (target := 145) before safe Parents.batch_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl receiver
  · exact slot_loan (d := 326) (idx := 13) (n := 0) (target := 145)
      rfl rfl rfl (fun _ => rfl) receiver
  exact batch_closure_free closure receiver

set_option maxHeartbeats 39000000 in
theorem prefix_free_loans (receiver : 165 ∉ keep)
    (safe : Foreign lib) (before : Before lib 7 j origin mem)
    (pc : j ∈ ScheduleSite.prefixed.columnLoans) : LoansAt 7 j false keep mem := by
  simp [ScheduleSite.columnLoans] at pc
  rcases pc with rfl | rfl | rfl | rfl | rfl
  · exact slot_loan (d := 203) (idx := 5) (n := 0) (target := 165)
      rfl rfl rfl (fun _ => rfl) receiver
  · exact prior_loan (src := 220) (pcs := []) (d := 316) (idx := 9) (n := 0)
      (target := 165) before safe Parents.nand_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl receiver
  · exact slot_loan (d := 346) (idx := 13) (n := 0) (target := 165)
      rfl rfl rfl (fun _ => rfl) receiver
  · exact prior_loan (src := 268) (pcs := [275]) (d := 363) (idx := 10) (n := 0)
      (target := 165) before safe Parents.nand_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl receiver
  exact slot_loan (d := 387) (idx := 13) (n := 0) (target := 165)
    rfl rfl rfl (fun _ => rfl) receiver

theorem batch_column_loans (safe : Foreign lib) (before : Before lib 6 j origin mem)
    (pc : j ∈ ScheduleSite.fused.columnLoans) : LoansAt 6 j false [171] mem :=
  batch_free_loans (by decide) (by decide) safe before pc

theorem prefix_column_loans (safe : Foreign lib) (before : Before lib 7 j origin mem)
    (pc : j ∈ ScheduleSite.prefixed.columnLoans) : LoansAt 7 j false [191] mem :=
  prefix_free_loans (by decide) safe before pc

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
