module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrChildren

@[expose] public section
/-! The shared caller layout for direct and stacked algebra verification. -/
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
structure AlgebraArgs where
  proof : Addr
  rows : List Datum
  mults : List Datum
  top : List Datum
  layers : List Datum
  sources : List Datum

def lookupField (proof : Addr) (k : Nat) := proof.field (.adt 245 none) k

def algebraRequests := Addr.root (.localSlot 8)
def noMasks := Datum.data 522 (some 0) []

def algebraKeep := [1,3,5,6,7,8,27,74,75,88]

structure AlgebraReady (g : AlgebraArgs) (m : Heap) : Prop where
  proof : m (.localSlot 6) = .pointer g.proof none
  plain : m (.localSlot 7) = noMasks
  rows : m (.localSlot 8) = .vector g.rows
  requests : m (.localSlot 27) = endView algebraRequests g.rows
  counts : OuterRead (lookupField g.proof 0) (.vector g.mults) m
  evals : OuterRead (lookupField g.proof 1) (.vector g.top) m
  layers : OuterRead (lookupField g.proof 2) (.vector g.layers) m
  sources : OuterRead (lookupField g.proof 3) (.vector g.sources) m

variable {g : AlgebraArgs}

theorem AlgebraReady.kept (st : AlgebraReady g mem) (save : SavedSlots algebraKeep mem after) :
    AlgebraReady g after :=
  ⟨(save.slot_eq (by decide)).trans st.proof,(save.slot_eq (by decide)).trans st.plain,
    (save.slot_eq (by decide)).trans st.rows,(save.slot_eq (by decide)).trans st.requests,
    st.counts.saved save,st.evals.saved save,st.layers.saved save,st.sources.saved save⟩

structure AlgebraViews (lib : Imports S) (i : Nat) : Prop where
  counts : ReadOnlyAt lib i 90 derefVec
  evals : ReadOnlyAt lib i 92 derefVec
  seed : ReadOnlyAt lib i 100 derefVec
  layers : ReadOnlyAt lib i 110 derefVec

theorem InnerCall.local_writer {inside : Heap}
    (call : InnerCall lib i j k d mem after x y ev inside)
    (writes : paths k = [.arg 0])
    (receiver : ev.request.values[0]? = some (localPointer slot))
    (saved : SavedSlots keep mem ev.taken) (fresh : d ∉ keep) (apart₀ : slot ∉ keep) :
    SavedSlots keep mem after := by
  obtain ⟨_,_,frame⟩ := call.frame
  have updates := (reply_iff.mp frame.returned).2
  have effect := call.changed
  rw [writes] at updates
  generalize ev.answer.changes = changes at updates effect
  cases updates with
  | cons head tail =>
    cases tail
    obtain ⟨a,v,_,_,rfl⟩ := head
    simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,HayateRustUllbcEffects.destination,
      HayateRustUllbcEffects.follow,receiver,localPointer,Datum.present,Datum.target,
      Option.bind_eq_bind,Option.bind_some,HayateRustUllbcStore.store,List.foldlM_nil] at effect
    rw [call.placed,←Option.some.inj effect]
    exact (saved.write _ apart₀).write _ fresh

theorem AlgebraChild.output {bytes₀ : List Token}
    (called : AlgebraChild machine path j k n ops hit ev) (log₀ : SameSession hit.start hit.stop bytes₀) :
    ops = bytes₀ := by
  have eq := log₀.emits.read
  rw [called.clock] at eq
  exact called.printed.trans eq

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
