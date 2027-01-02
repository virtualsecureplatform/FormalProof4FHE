module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSlotRoute

@[expose] public section
/-! Identify the public geometry used by each decomposition wrapper, before gate and lane expansion. -/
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

def baseRole (b : Bool) (ver : Entry) : Fin 4 :=
  match b,ver with
  | true,.direct16 => 1
  | true,_ => 0
  | false,.direct16 => 3
  | false,_ => 2

def baseDepth (b : Bool) (ver : Entry) :=
  match b,ver with
  | true,.direct16 => 21
  | true,_ => 18
  | false,.direct16 => 11
  | false,_ => 8

def lookupWords (b : Bool) (ver : Entry) : List ProfileWord :=
  [⟨baseRole b ver,0,baseDepth b ver⟩,⟨baseRole b ver,1,8⟩]

def helperSlot : Entry → Nat
  | .direct16 => 4
  | _ => 3

def roleParam (b : Bool) := if b then 1 else 2
def roleCell (b : Bool) := if b then 102 else 411
def roleRef (b : Bool) := if b then parameterRef 102 else Datum.pointer (stageAddr 411) none

structure RoleProfile (b : Bool) (ver : Entry) (m : Heap) (ptr : Addr) (root : Nat) : Prop where
  ref : m (.localSlot (roleParam b)) = roleRef b
  record : m (.allocation (roleCell b)) = parameterRecord ptr
  location : base ptr = some (.allocation root)
  depth : (geometryWord (profileRole ptr (baseRole b ver)) 0).load m = some (.bits (baseDepth b ver))
  width : (geometryWord (profileRole ptr (baseRole b ver)) 1).load m = some (.bits 8)

theorem RoleProfile.of_parameters
    (ref : mem (.localSlot (roleParam b)) = roleRef b)
    (params : ParameterSet mem ptr (roleCell b) ids (lookupWords b ver))
    (loc : base ptr = some (.allocation root)) :
    RoleProfile b ver mem ptr root :=
  ⟨ref,params.cell,loc,params.geometry _ List.mem_cons_self,
    params.geometry _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem RoleProfile.sent (params : RoleProfile b ver mem ptr root)
    (ops : SavedSlots [] mem after)
    (arg : enter k after xs (.localSlot d) = value push (rolePointer ptr (baseRole b ver))) :
    HelperAt .direct16 d (baseDepth b ver) (2*root+1)
      (migrate push (profileRole ptr (baseRole b ver))) (enter k after xs) := by
  refine ⟨arg,pushed_allocation (ptr := profileRole ptr (baseRole b ver)) params.location,?_,?_⟩
  · have read := (mirror k after xs).load (geometryWord (profileRole ptr (baseRole b ver)) 0)
    rw [same_root_read (loc := show base (geometryWord (profileRole ptr (baseRole b ver)) 0) =
      some (.allocation root) from params.location) (ops.allocations _),params.depth] at read
    exact read
  have read := (mirror k after xs).load (geometryWord (profileRole ptr (baseRole b ver)) 1)
  rw [same_root_read (loc := show base (geometryWord (profileRole ptr (baseRole b ver)) 1) =
    some (.allocation root) from params.location) (ops.allocations _),params.width] at read
  exact read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
