module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafViews

@[expose] public section
/-! Recover the actual inputs and boolean output of the terminal check from the execution. -/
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

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

structure CompareReady (g : AlgebraArgs) (rows coins trials pt cur scs : List Datum)
    (mem : Heap) : Prop where
  inputs : LeafInput g rows coins trials pt cur mem
  source : mem (.localSlot 286) = .vector scs
  requests : mem (.localSlot 302) = localView 8 g.rows
  forms : FullRequests 303 rows mem
  tickets : mem (.localSlot 304) = localView 128 coins
  claims : mem (.localSlot 308) = localView 210 cur
  values : mem (.localSlot 313) = localView 286 scs

theorem LeafInput.prepare (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (path : Walk lib (algebraFor ver) [207,213,217] mem after)
    (out : mem (.localSlot 286) = .vector scs) :
    SavedSlots compareKeep mem after ∧ CompareReady g rows coins trials pt cur scs after := by
  obtain ⟨_,a,tail⟩ := path.uncons
  obtain ⟨_,b,c⟩ := tail.uncons
  obtain ⟨ptr,table,loaded⟩ := input.table.vector
  obtain ⟨s₁,rs,fs,tickets⟩ := input.coin_view methods a table
  obtain ⟨s₂,cs,claims⟩ := leaf_claims methods b tickets
    ((s₁.slot_eq (by decide)).trans input.claims)
  obtain ⟨s₃,ys,pieces⟩ := leaf_projected methods c.single claims
    ((s₂.slot_eq (by decide)).trans ((s₁.slot_eq (by decide)).trans out))
  have kept := s₂.trans (s₃.thin (by decide))
  have saved := s₁.trans (kept.thin (by decide))
  exact ⟨saved,input.kept (saved.thin (by decide)),(saved.slot_eq (by decide)).trans out,
    (kept.slot_eq (by decide)).trans rs,⟨ptr,(kept.slot_eq (by decide)).trans fs,loaded.saved saved⟩,
    (s₃.slot_eq (by decide)).trans cs,ys,pieces⟩

theorem CompareReady.terminal (ready : CompareReady g rows coins trials pt cur scs mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (step : Transition lib (algebraFor ver) 219 mem after) :
    SavedSlots compareKeep mem after ∧ ∃ flag,
      ops₀.terminal g.rows rows coins cur scs = some flag ∧
      after (.localSlot 301) = .bits flag.toNat := by
  obtain ⟨m,e,call⟩ := pure_step (d := 301) (fn := 1377) step methods.compare
    (by cases ver <;> rfl)
  obtain ⟨ptr,fs,read⟩ := ready.forms.vector
  have same := call.ops.kept (keep := [302,303,304,308]) (by cases ver <;> rfl)
  have vs : m (.localSlot 312) = localView 286 scs :=
    call.ops.slice (lo := 0) (a := 47176) (b := 22418) (c := 533) (e := 47175)
      ready.values (by cases ver <;> rfl) (by cases ver <;> rfl)
  have keep := call.saved compareKeep (by cases ver <;> rfl)
  have a := (call.moved 0 302 (by cases ver <;> rfl)).trans
    (congrArg some ((same.slot_eq (by decide)).trans ready.requests))
  have b := (call.moved 1 303 (by cases ver <;> rfl)).trans
    (congrArg some ((same.slot_eq (by decide)).trans fs))
  have c := (call.moved 2 304 (by cases ver <;> rfl)).trans
    (congrArg some ((same.slot_eq (by decide)).trans ready.tickets))
  have d := (call.moved 3 308 (by cases ver <;> rfl)).trans
    (congrArg some ((same.slot_eq (by decide)).trans ready.claims))
  have e₀ := (call.moved 4 312 (by cases ver <;> rfl)).trans (congrArg some vs)
  have claims := ready.inputs.kept (keep.thin (by decide))
  have forms : borrowSlice e.taken (endView ptr rows) = some rows :=
    vector_view (read.saved keep).read
  have result := call.answer
  simp only [LeafOperations.compare,a,b,c,d,e₀,Option.bind_eq_bind,Option.bind_some,forms,
    local_vector_view claims.ready.rows,local_vector_view claims.tickets,
    local_vector_view claims.claims,
    local_vector_view ((keep.slot_eq (by decide)).trans ready.source)] at result
  obtain ⟨flag,ran,eq⟩ := Option.bind_eq_some_iff.mp result
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),flag,ran,
    call.stored.trans (Option.some.inj eq).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
