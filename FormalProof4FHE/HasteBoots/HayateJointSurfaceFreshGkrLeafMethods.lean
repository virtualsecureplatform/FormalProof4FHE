module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafLoop

@[expose] public section
/-! Use the actual vector views at the three lookup terminal operations. -/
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

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

structure LeafQuery where
  matrices : List Datum
  postMatrix : Option Datum

def LeafQuery.encode (q : LeafQuery) :=
  Datum.data 368 none [.vector q.matrices,match q.postMatrix with
    | none => .data 376 (some 0) []
    | some m => .data 376 (some 1) [m]]

/-- Translated scalar query, source projection and terminal comparison.
    An inner none is an ordinary Rust error. The outer Option also models
    inability to decode the supplied operands or evaluate the translation. -/
structure LeafOperations where
  scalar : Nat → List Datum → Option (Option LeafQuery)
  project : Datum → List Datum → Option (Option (List Datum))
  terminal : List Datum → List Datum → List Datum → List Datum → List Datum → Option Bool

def leafReply {X : Type} (tag : Nat) (put : X → Datum) : Option X → Datum
  | some v => okValue tag (put v)
  | none => .data tag (some 1) [.tuple []]

def LeafOperations.query (ops₀ : LeafOperations) : PureFn := fun m xs => do
  let .bits n ← xs[0]? | none
  let .bits 8 ← xs[1]? | none
  let point ← borrowSlice m (← xs[2]?)
  return leafReply 371 LeafQuery.encode (← ops₀.scalar n point)

def LeafOperations.sources (ops₀ : LeafOperations) : PureFn := fun m xs => do
  let q ← borrowOne m (← xs[0]?)
  let .bits 8 ← xs[1]? | none
  let table ← borrowSlice m (← xs[2]?)
  return leafReply 784 Datum.vector (← ops₀.project q table)

def LeafOperations.compare (ops₀ : LeafOperations) : PureFn := fun m xs => do
  let rs ← borrowSlice m (← xs[0]?)
  let fs ← borrowSlice m (← xs[1]?)
  let tickets ← borrowSlice m (← xs[2]?)
  let claims ← borrowSlice m (← xs[3]?)
  let out ← borrowSlice m (← xs[4]?)
  return Datum.bits (← ops₀.terminal rs fs tickets claims out).toNat

structure LeafMethods (lib : Imports S) (i : Nat) (ops₀ : LeafOperations) : Prop where
  point : ReadOnlyAt lib i 162 derefVec
  scalar : ReadOnlyAt lib i 165 ops₀.query
  values : ReadOnlyAt lib i 182 derefVec
  sources : ReadOnlyAt lib i 190 ops₀.sources
  coins : ReadOnlyAt lib i 207 derefVec
  claims : ReadOnlyAt lib i 213 derefVec
  projected : ReadOnlyAt lib i 217 derefVec
  compare : ReadOnlyAt lib i 219 ops₀.compare

variable {ops₀ : LeafOperations}

theorem LeafInput.point_view (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 162 mem after) :
    SavedSlots leafKeep mem after ∧ after (.localSlot 277) = .bits 8 ∧
      after (.localSlot 279) = localView 209 pt := by
  obtain ⟨m,_,call⟩ := pure_step (d := 279) (fn := 509) trn methods.point
    (by cases ver <;> rfl)
  have lanes : m (.localSlot 277) = .bits 8 := by
    apply call.ops.extract (lo := 2) (len := 1) input.width (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have ref : m (.localSlot 280) = localPointer 209 :=
    call.ops.set (idx := 7) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have point := (call.ops.kept (keep := [209]) (by cases ver <;> rfl)).slot_eq List.mem_cons_self
  have saved := call.after_locals (keep := [277]) (by cases ver <;> rfl) (by decide)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),(saved.slot_eq (by decide)).trans lanes,
    call.vector_slot (point.trans input.point) ref (by cases ver <;> rfl) (by cases ver <;> rfl)⟩

theorem LeafInput.scalar_result (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 165 mem after)
    (lanes : mem (.localSlot 277) = .bits 8)
    (view : mem (.localSlot 279) = localView 209 pt) :
    SavedSlots leafKeep mem after ∧ ∃ n result, ops₀.scalar n pt = some result ∧
      after (.localSlot 271) = leafReply 371 LeafQuery.encode result := by
  obtain ⟨m,e,call⟩ := pure_step (d := 271) (fn := 513) trn methods.scalar
    (by cases ver <;> rfl)
  have width := (call.ops.kept (keep := [277]) (by cases ver <;> rfl)).slot_eq List.mem_cons_self
  have point : m (.localSlot 278) = localView 209 pt := by
    exact call.ops.slice (lo := 0) (a := 47144) (b := 22418) (c := 533) (e := 31437)
      view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have kept := call.saved leafKeep (by cases ver <;> rfl)
  have a := (call.moved 1 277 (by cases ver <;> rfl)).trans (congrArg some (width.trans lanes))
  have b := (call.moved 2 278 (by cases ver <;> rfl)).trans (congrArg some point)
  have read := local_vector_view ((kept.slot_eq (by decide)).trans input.point)
  have result := call.answer
  simp only [LeafOperations.query,a,b,Option.bind_eq_bind,Option.bind_some,read] at result
  obtain ⟨v,_,result⟩ := Option.bind_eq_some_iff.mp result
  cases v <;> try contradiction
  obtain ⟨out,ran,eq⟩ := Option.bind_eq_some_iff.mp result
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),_,out,ran,
    call.stored.trans (Option.some.inj eq).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
