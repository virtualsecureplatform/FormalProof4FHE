module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectRegistry

@[expose] public section
/-! Pass the ordered registry through both direct slice reborrows into the algebra verifier. -/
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

variable {left₀ right₀ roots₀ : List Datum} {p₀ p₁ p₂ : Addr}
open Loop.Wiring.Scratch (locals_kept)
open Parents (localPointer)
variable {build : RegistryBuilders}
def registryLoan (b : Bool) := if b then 83 else 71

theorem RegistrySize.sent (data : RegistrySize b mem)
    (methods : JobMethods lib make (jobSite b .direct16))
    (walk : Walk lib (jobSite b .direct16).outer
      (jobSite b .direct16).forward mem after)
    (sent : Sends (jobSite b .direct16).outer (jobSite b .direct16).handoff 21 after inner) :
    SliceSize 3 (basisSlots b) inner := by
  let js := jobSite b .direct16
  have path : Walk lib js.outer [js.views,js.borrowPC,js.formsPC] mem after := by
    cases b <;> exact walk
  obtain ⟨rows,stored,len⟩ := data
  obtain ⟨_,first,more⟩ := path.uncons
  obtain ⟨_,second,last⟩ := more.uncons
  obtain ⟨_,_,read⟩ := pure_step (d := registryLoan b) (fn := 111)
    first (methods.sources (by cases b <;> rfl)) (by cases b <;> rfl)
  have vector := ((read.ops.kept (keep := [orderedListSlot b])
    (by cases b <;> rfl)).slot_eq List.mem_cons_self).trans stored
  have view := read.vector_slot (dst := registryLoan b+1) vector
    (read.ops.set (idx := 14) (len := 2) (by cases b <;> rfl) (fun _ => by cases b <;> rfl))
    (by cases b <;> rfl) (by cases b <;> rfl)
  rw [endView,len] at view
  obtain ⟨_,_,loan⟩ := pure_step (d := js.rowPtr) (fn := 372)
    second methods.rows (by cases b <;> rfl)
  have ptr₀ := loan.ops.slice (dst := registryLoan b-1) (lo := 0)
    (a := if b then 19635 else 19634) (b := 7566) (c := 533) (e := if b then 19634 else 29925)
    view (by cases b <;> rfl) (by cases b <;> rfl)
  have save := loan.after_locals (keep := [registryLoan b-1]) (by cases b <;> rfl)
    (by cases b <;> decide)
  obtain ⟨_,_,final⟩ := pure_step (d := js.linearPtr) (fn := 373)
    last.single methods.forms (by cases b <;> rfl)
  have held := save.trans (final.kept (by cases b <;> rfl) (by cases b <;> decide))
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) (by cases b <;> rfl)
  have copy := ((held.trans (ops.kept (by cases b <;> rfl))).slot_eq List.mem_cons_self).trans ptr₀
  exact ⟨_,(args 2 (registryLoan b-1) (by cases b <;> rfl)).trans (congrArg (value push) copy)⟩

theorem direct_inner_slice (read : SliceSize 3 n origin) (call : Nested lib 21 0 23 origin after) :
    SliceSize 3 n after := by
  obtain ⟨p,view⟩ := read
  obtain ⟨_,prior,sent⟩ := call
  obtain rfl := row_origin prior rfl (by decide +kernel) (by decide)
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) rfl
  have ptr₀ := ops.slice (lo := 13) (dst := 15) (a := 19372) (b := 7566) (c := 533)
    (e := 20976) view rfl rfl
  exact ⟨_,(args 2 15 rfl).trans (congrArg (value push) ptr₀)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
