module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBaseDegree

@[expose] public section
/-! Track the exact depth and lane count read from the ordinary role record or stacked PCS helper. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

def helperField (ver : Entry) (ptr : Addr) (slot : Nat) :=
  match ver with
  | .direct16 => geometryWord ptr slot
  | _ => ptr.field (.adt 628 none) (slot+1)

def helperReader (ver : Entry) (slot : Nat) : PureFn := fun mem xs =>
  match xs with
  | [.pointer p none] => (helperField ver p slot).load mem
  | _ => none

structure HelperAt (ver : Entry) (slot n ℓ : Nat) (ptr : Addr) (mem : Heap) : Prop where
  arg : mem (.localSlot slot) = .pointer ptr none
  location : base ptr = some (.allocation ℓ)
  depth : (helperField ver ptr 0).load mem = some (.bits n)
  width : (helperField ver ptr 1).load mem = some (.bits 8)

theorem HelperAt.root (view : HelperAt ver slot n ℓ ptr mem) : atRow slot ℓ mem := by
  rw [atRow,view.arg]
  exact view.location

theorem HelperAt.held (view : HelperAt ver slot n ℓ ptr mem)
    (kept : RowKept keep ℓ mem after) (live : slot ∈ keep) :
    HelperAt ver slot n ℓ ptr after := by
  have loc (d : Nat) : base (helperField ver ptr d) = some (.allocation ℓ) := by
    cases ver <;> exact view.location
  exact ⟨(kept.slot_eq live).trans view.arg,view.location,
    (same_root_read (loc 0) kept.cell).trans view.depth,
    (same_root_read (loc 1) kept.cell).trans view.width⟩

theorem pushed_allocation (loc : base ptr = some (.allocation ℓ)) :
    base (migrate push ptr) = some (.allocation (2*ℓ+1)) := by
  induction ptr with
  | root r =>
    have eq : r = .allocation ℓ := Option.some.inj loc
    subst r
    rfl
  | staticText => contradiction
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih loc

theorem HelperAt.sent (view : HelperAt ver slot n ℓ ptr mem)
    (pass : SavedSlots [slot] mem after) (placed : enter k after xs (.localSlot d) =
      value push (.pointer ptr none)) :
    HelperAt ver d n (2*ℓ+1) (migrate push ptr) (enter k after xs) := by
  have current := view.held (row_kept pass) List.mem_cons_self
  refine ⟨placed,?_,?_,?_⟩
  · exact pushed_allocation view.location
  · have loaded := (mirror k after xs).load (helperField ver ptr 0)
    rw [current.depth] at loaded
    cases ver <;> exact loaded
  have loaded := (mirror k after xs).load (helperField ver ptr 1)
  rw [current.width] at loaded
  cases ver <;> exact loaded

theorem RowImport.restrict (safe : RowImport lib i j slot more)
    (sub : keep.all more.contains = true) : RowImport lib i j slot keep := by
  intro x m q a y issued call
  have ok := safe x m q a y issued call
  exact List.all_eq_true.mpr fun c active => row_thin sub (List.all_eq_true.mp ok c active)

theorem row_walk (walk : Walk lib i pcs origin mem)
    (clean : lib.cleanup = Parents.discard) (root : atRow slot ℓ origin)
    (live : slot ∈ keep) (safe : ∀ j ∈ pcs, RowImport lib i j slot keep)
    (all : pcs.all (plainBlock keep i) = true) : RowKept keep ℓ origin mem := by
  induction walk with
  | nil => exact RowKept.refl _ _ _
  | cons first _ ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨block,loans⟩ := Bool.and_eq_true_iff.mp ok
    have held := row_transition first live root (safe _ List.mem_cons_self) clean
      (no_row_loans loans) block
    exact held.trans (ih (held.address live root)
      (fun _ h => safe _ (List.mem_cons_of_mem _ h)) more)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
