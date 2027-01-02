module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackBorrow

@[expose] public section
/-! Resolve the query move and the per-gate dereference on the same path. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {gateCols matrix : List Datum} {b : Bool} {ver : Entry} {pAddr : Addr}
def FoldSite.scalarSlot (fs : FoldSite) := fs.evalView - 2

structure LookupColumns (fs : FoldSite) (ptr : Addr) (points gateCols : List Datum)
    (slot : Nat) (mem : Heap) : Prop where
  query : mem (.localSlot fs.scalarSlot) = .vector points
  slice : mem (.localSlot slot) = endView ptr gateCols
  table : OuterRead ptr (.vector gateCols) mem

theorem FoldSite.lookup_columns
    (calls : AssemblyCalls lib fs build)
    (trn : Transition lib fs.parent fs.readValues mem after)
    (query : mem (.localSlot fs.lookupPoints) = .vector points)
    (source : mem (.localSlot fs.dataSlot) = .pointer (fs.envelope api ℓ) none)
    (cell : OuterRead (fs.gateTable api ℓ) (.vector gateCols) mem) :
    LookupColumns fs (fs.gateTable api ℓ) points gateCols fs.evalView after := by
  obtain ⟨m,_,call⟩ := pure_step (d := fs.evalView) (fn := 165) trn calls.values
    (by cases fs <;> rfl)
  have arg : m (.localSlot fs.scalarSlot) = .vector points := by
    refine call.ops.extract (lo := 5) (len := 1) query (by cases fs <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases fs <;> rfl
  have ptr : m (.localSlot (fs.evalView+1)) = .pointer (fs.gateTable api ℓ) none := by
    refine call.ops.extract (lo := 10) (len := 2) source (by cases fs <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases fs <;> rfl
  have saved := call.after_locals (keep := [fs.scalarSlot]) (by cases fs <;> rfl)
    (by cases fs <;> decide)
  have moved := (call.moved 0 (fs.evalView+1) (by cases fs <;> rfl)).trans (congrArg some ptr)
  exact ⟨(saved.slot_eq List.mem_cons_self).trans arg,
    call.outer_view moved cell (by cases fs <;> rfl),
    cell.saved (call.kept (keep := []) (by cases fs <;> rfl) (by simp))⟩

def FoldSite.gateSlotAtCall (fs : FoldSite) :=
  if fs.main then fs.evalView-1 else fs.evalView

theorem LookupColumns.finish
    (ready : LookupColumns fs ptr points gateCols fs.evalView mem)
    (calls : AssemblyCalls lib fs build)
    (path : Walk lib fs.parent fs.remaining mem after) :
    LookupColumns fs ptr points gateCols fs.gateSlotAtCall after := by
  unfold FoldSite.remaining at path
  unfold FoldSite.gateSlotAtCall
  split at path
  · rename_i main
    rw [ite_eq_left main]
    obtain ⟨m,_,sent⟩ := pure_step (d := fs.extrasSlot) (fn := 191) path.single
      (calls.empty main) (by cases fs <;> first | contradiction | rfl)
    have moved : m (.localSlot (fs.evalView-1)) = endView ptr gateCols :=
      sent.ops.slice (lo := 0) (a := fs.coeffTy + 8) (b := 11062) (c := 533)
        (e := fs.coeffTy + 7) ready.slice
        (by cases fs <;> first | contradiction | rfl) (by cases fs <;> first | contradiction | rfl)
    have saved := sent.after_locals (keep := [fs.evalView-1])
      (by cases fs <;> first | contradiction | rfl) (by cases fs <;> decide)
    have keep := sent.kept (keep := [fs.scalarSlot])
      (by cases fs <;> first | contradiction | rfl) (by cases fs <;> decide)
    exact ⟨(keep.slot_eq List.mem_cons_self).trans ready.query,
      (saved.slot_eq List.mem_cons_self).trans moved,ready.table.saved keep⟩
  rename_i key
  rw [ite_eq_right key]
  cases path
  exact ready

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
