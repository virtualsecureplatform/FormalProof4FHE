module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateLengths

@[expose] public section
/-! Lift the usize equality back to the original vector length, preserving the proof pointer. -/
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
open HayateRustUllbc (Invocation)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcCall (prepare)
open Loop.Wiring.Prelude (initialSteps)
open Loop (overwrite)
open Loop.Wiring (front)
variable {pcs : List Nat} {packet : Datum}

theorem vector_kept (prior : VectorAt decl n mem) (kept : Loop.Wiring.Kept [4] mem after) :
    VectorAt decl n after := by
  obtain ⟨p,rs,ref,ext,read,len⟩ := prior
  exact ⟨p,rs,(kept.slot_eq (by decide)).trans ref,ext,
    (kept.load (a₀ := finalRows decl p) ext).trans read,len⟩

theorem checked_rows {test dest : Nat}
    (std : Loop.Wiring.Prelude.Methods lib radix other) (top : i < count)
    (vec : VectorAt decl n mem) (gates : GateSlice k mem 3) (small : k < 2^64)
    (path : Walk lib i (0 :: 2 :: pcs) mem before)
    (step : Transition lib i j before first) (endp : EdgeAt lib i test dst first after)
    (proof : (0 :: 2 :: pcs).all (Loop.Wiring.Prelude.clear [4] i) = true)
    (save : Loop.Wiring.Prelude.clear [3] i 0 = true)
    (carry : (pcs ++ [j]).all (Loop.Wiring.Prelude.clear [11] i) = true)
    (length : ∀ (m m' : Heap) (p : Addr), Transition lib i 2 m m' →
      m (.localSlot 3) = .pointer p (some k) → m' (.localSlot 11) = .bits k)
    (pos : early i j = true) (pc : Loop.producer i j = some (d,153))
    (borrow : ∀ p, before (.localSlot 4) = .pointer p none →
      Wired i j before [.pointer (finalRows decl p) none] [])
    (rule : acceptsZero i test dst dest = true)
    (computed : Loop.Word first 11 k → Loop.Word first d n →
      signal i test dest first = some (unequal n k)) : n = k := by
  have row := rows_length step std pos pc (vector_kept vec (path.kept std.safe proof)) borrow
  obtain ⟨p,ptr⟩ := gates
  obtain ⟨m,introStep,tail⟩ := path.uncons
  obtain ⟨m',read,later⟩ := tail.uncons
  have countAt := length _ _ p read (introStep.retained std.safe ptr save)
  have rest : Walk lib i (pcs ++ [j]) m' first := later.append (.cons step (.nil _))
  have gate := ((rest.kept std.safe carry).slot_eq (by decide)).trans countAt
  exact endp.compare top rule row.2 small (computed ⟨gate,small⟩ row)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
