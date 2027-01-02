module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleProfile

@[expose] public section
/-! Resolve the field loads for direct helpers and the two stacked base parameters. -/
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
set_option maxRecDepth 135000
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

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

def lookupParam : Bool → Entry → Nat
  | true,.direct16 => 204
  | true,.batch => 330
  | true,.general17 => 350
  | false,.direct16 => 223
  | false,_ => 418

theorem RoleProfile.direct_main (params : RoleProfile true .direct16 mem ptr root)
    (safe : Storage lib) (path : Before lib 5 168 origin mem) (ops : Locals 5 168 mem m) :
    m (.localSlot 204) = rolePointer ptr 1 := by
  obtain ⟨_,_,start,held,last⟩ := safe.between_calls (src := 160) (pcs := [164])
    (keep := [1,204]) path ops (certified_segment (by decide +kernel))
  have live := start.kept (keep := [1]) rfl
  have ref := (live.slot_eq (by decide)).symm.trans ((held.slot (by decide)).symm.trans params.ref)
  have record := (live.allocations 102).symm.trans ((held (.allocation 102) rfl).symm.trans
    params.record)
  rw [last.slot_eq (by decide),held.slot (by decide)]
  apply load_part (lo := 26) (len := 2) (src := 1) start rfl
  intro m saved
  rw [←overwrite ((saved.slot_eq List.mem_cons_self).trans ref),
    ←allocated_value ((saved.allocations _).trans record)]
  rfl

theorem RoleProfile.direct_key (params : RoleProfile false .direct16 mem ptr root)
    (safe : Storage lib) (path : Before lib 19 175 origin mem) (ops : Locals 19 175 mem m) :
    m (.localSlot 223) = rolePointer ptr 3 := by
  obtain ⟨_,_,start,held,last⟩ := safe.between_calls (src := 172) (pcs := [])
    (keep := [2,223]) path ops (certified_segment (by decide +kernel))
  have live := start.kept (keep := [2]) rfl
  have ref := (live.slot_eq (by decide)).symm.trans ((held.slot (by decide)).symm.trans params.ref)
  have record := (live.allocations 411).symm.trans ((held (.allocation 411) rfl).symm.trans
    params.record)
  rw [last.slot_eq (by decide),held.slot (by decide)]
  apply load_part (lo := 17) (len := 2) (src := 2) start rfl
  intro m saved
  rw [←overwrite ((saved.slot_eq List.mem_cons_self).trans ref),
    ←allocated_value ((saved.allocations _).trans record)]
  rfl

theorem RoleProfile.borrow (params : RoleProfile b ver mem ptr root)
    (safe : Storage lib) (path : Before lib (role b ver) (lookupBlock b ver) origin mem)
    (ops : Locals (role b ver) (lookupBlock b ver) mem m) :
    m (.localSlot (lookupParam b ver)) = rolePointer ptr (baseRole b ver) := by
  cases ver with
  | direct16 =>
    cases b
    · exact params.direct_key safe path ops
    exact params.direct_main safe path ops
  | _ =>
    apply load_part (lo := if b then 20 else 18) (len := 2) (src := roleParam b) ops
      (by cases b <;> rfl)
    intro m saved
    rw [←overwrite ((saved.slot_eq List.mem_cons_self).trans params.ref),
      ←allocated_value ((saved.allocations _).trans params.record)]
    cases b <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
