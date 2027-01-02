module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatInstall

@[expose] public section
/-! Source state for the outer request loop and the ordered transcript of posted request indices. -/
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
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
def requestLabel := utf8 "shared lookup challenge request"
def postRequest := borrowedBytes (fun v => v.bits?.map HayatePayload.ordinal) requestLabel

structure TopMethods (machine : Imports (State α T)) : Prop where
  length : Records machine 68 0 (quietRead sliceSize)
  allocate : Records machine 68 2 (quietRead emptySources)
  size : Records machine 68 5 (quietRead sliceSize)
  postIndex : Records machine 68 10 (appendRead requestLabel postRequest)
  mults : Records machine 68 15 (quietRead derefVec)

structure TopArgs where
  id : Nat
  requests : Addr
  counts : Addr
  evals : Addr
  rows : List Datum
  mults : List Datum
  top : List Datum

def topKeep := [1,2,3,4,5,8]
def topBase := [1,2,3,4,8]

structure TopInput (ta : TopArgs) (m : Heap) : Prop where
  tx : m (.localSlot 1) = allocated ta.id
  requests : m (.localSlot 2) = endView ta.requests ta.rows
  counts : m (.localSlot 3) = endView ta.counts ta.mults
  top : m (.localSlot 4) = endView ta.evals ta.top
  data : IsolatedRead ta.id ta.requests (.vector ta.rows) m
  mults : IsolatedRead ta.id ta.counts (.vector ta.mults) m
  evals : IsolatedRead ta.id ta.evals (.vector ta.top) m

structure TopIndex (ta : TopArgs) (idx : Nat) (m : Heap) : Prop extends TopInput ta m where
  current : m (.localSlot 8) = .bits idx

structure TopState (ta : TopArgs) (idx : Nat) (seen : List Datum) (m : Heap) : Prop
    extends TopIndex ta idx m where
  tickets : m (.localSlot 5) = .vector seen

variable {ta : TopArgs}

theorem TopInput.kept (args : TopInput ta mem) (held : SavedSlots [1,2,3,4] mem after) :
    TopInput ta after :=
  ⟨(held.slot_eq (by decide)).trans args.tx,(held.slot_eq (by decide)).trans args.requests,
    (held.slot_eq (by decide)).trans args.counts,(held.slot_eq (by decide)).trans args.top,
    args.data.kept held,args.mults.kept held,args.evals.kept held⟩

theorem TopIndex.across (st : TopIndex ta idx mem) (held : Across ta.id topBase mem after) :
    TopIndex ta idx after :=
  ⟨⟨(held.slot_eq (by decide)).trans st.tx,(held.slot_eq (by decide)).trans st.requests,
    (held.slot_eq (by decide)).trans st.counts,(held.slot_eq (by decide)).trans st.top,
    st.data.preserved held,st.mults.preserved held,st.evals.preserved held⟩,
    (held.slot_eq (by decide)).trans st.current⟩

theorem TopState.kept (st : TopState ta idx seen mem) (held : SavedSlots topKeep mem after) :
    TopState ta idx seen after :=
  ⟨st.toTopIndex.across (Across.of_saved (held.thin (by decide))),
    (held.slot_eq (by decide)).trans st.tickets⟩

def topCleanup := [24,25]
theorem top_cleanup : cleanupCode 68 topCleanup = true := by decide +kernel

theorem repeat_success
    (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 68 post y (some 17) mem x) (ok : passed 68 post) :
    tagOrBits (mem (.localSlot 22)) = some 0 := by
  exact ran.required (dst := 21) (branchPC₀ := 18) (badPC := 20) ok clean (by decide) rfl
    (by decide +kernel) (fun _ => rfl) (by decide +kernel)
    (fun _ _ _ _ _ _ => ⟨_,rfl⟩) top_cleanup (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
