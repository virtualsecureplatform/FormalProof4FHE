module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSignals
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowPaths

@[expose] public section
/-! Identify the length read by Vec::len and the two usize comparisons on final rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open Loop.Wiring.Prelude (Walk rotPrior rotPath_ok prePrior prePath_ok Methods Radix Other)
open Loop (outgoing Word signal same_value unequal)
open Parents (VectorAt finalRows)
open Loop.Wiring (Wired)
open HayateRustUllbcHeap renaming Address → Addr
variable {radix : Radix} {other : Other} {zone : Nat → Bool} {prev : Nat}
    {ty d slot : Nat} {ptr : Addr} {keep : List Nat}
open Loop.Wiring.Prelude (early primitive GateSlice)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring (taken)
variable {rows : List Datum} {before : Heap} {decl : Nat}

theorem length_value (out : Loop.Wiring.Outer ptr) (data : ptr.load mem = some (.vector rows))
    (args : Wired i j mem [.pointer ptr none] [])
    (read : Loop.Wiring.Prelude.primitive radix other 153 (taken i j mem) [.pointer ptr none] =
      some (after (.localSlot d))) : Loop.Word after d rows.length := by
  have atCall := (args.saved.load out).trans data
  change (Loop.StdLib.length _ [.pointer ptr none]).map Reply.value = _ at read
  have len : vectorLen (taken i j mem) (.pointer ptr none) = some rows.length := by
    simp only [vectorLen,Datum.target,Option.bind_eq_bind,Option.bind_some,atCall]
  simp only [Loop.StdLib.length,len,Option.bind_eq_bind,Option.bind_some] at read
  split at read
  · rename_i small
    exact ⟨(Option.some.inj read).symm,small⟩
  contradiction

theorem rows_length (step : Transition lib i j mem after) (std : Loop.Wiring.Prelude.Methods lib radix other)
    (pos : early i j = true) (pc : Loop.producer i j = some (d,153))
    (input : VectorAt decl n mem)
    (borrow : ∀ p, mem (.localSlot 4) = .pointer p none →
      Wired i j mem [.pointer (finalRows decl p) none] []) : Loop.Word after d n := by
  obtain ⟨p,rs,address,outside,data,rfl⟩ := input
  have args := borrow p address
  exact length_value (ptr := finalRows decl p) outside data args (step.foreign std pos pc args)

theorem fused_test (gate : Loop.Word mem 11 k) (row : Loop.Word mem 24 n) :
    signal fused.id 22 23 mem = some (unequal n k) := by
  rw [←gate.store,←row.store]
  rfl

theorem prefix_test (gate : Loop.Word mem 11 k) (row : Loop.Word mem 88 n) :
    signal prefixed.id 82 87 mem = some (unequal n k) := by
  rw [←gate.store,←row.store]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
