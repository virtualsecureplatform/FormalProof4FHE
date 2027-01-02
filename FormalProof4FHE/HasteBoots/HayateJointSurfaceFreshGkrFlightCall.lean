module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrFlightAccepted

@[expose] public section
/-! Pass the canonical request vector and the shared helper through algebra's actual preflight call. -/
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

def algebraFlight (g : AlgebraArgs) (tx root n : Nat) (ptr : Addr) : IssueArgs :=
  ⟨2*tx+1,16,migrate push ptr,2*root+1,n,g.rows⟩

theorem AlgebraEntry.sent_preflight
    (st : AlgebraEntry g ℓ tx mem) (requests : AlgebraRequests g mem)
    (helper : HelperAt ver 2 n root ptr mem) (degree : SixthDegree mem)
    (stable : value push (.vector g.rows) = .vector g.rows)
    (call : InnerCall lib (algebraFor ver) 29 (preflightFor ver) 79 mem after x y ev inner) :
    IssueInput ver (algebraFlight g tx root n ptr)
      (enter (preflightFor ver) ev.taken ev.request.values) := by
  obtain ⟨_,_,frame⟩ := call.frame
  obtain ⟨m,prep⟩ := call.prepared
  have saved := prep.saved [1,2,8,27] (by cases ver <;> rfl)
  have next : m (.localSlot 80) = allocated tx :=
    prep.ops.extract (lo := 5) (len := 1) st.txRef (by cases ver <;> rfl)
      (fun _ h => by rw [←overwrite h]; cases ver <;> rfl)
  have arg : m (.localSlot 81) = .pointer ptr none :=
    prep.ops.extract (lo := 7) (len := 1) helper.arg (by cases ver <;> rfl)
      (fun _ h => by rw [←overwrite h]; cases ver <;> rfl)
  have slice := prep.ops.slice (lo := 11) (dst := 83) (a := 46663) (b := 19642) (c := 533)
    (e := 46806) requests.view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have passedArg := prep.argument frame.size (n := 1) (d := 81) (by cases ver <;> rfl)
  rw [arg] at passedArg
  refine ⟨(prep.argument frame.size (n := 0) (d := 80) (by cases ver <;> rfl)).trans
    (congrArg (value push) next),helper.sent (saved.thin (by decide)) passedArg,
    (prep.argument frame.size (n := 3) (d := 83) (by cases ver <;> rfl)).trans
    (congrArg (value push) slice),?_,(degree.saved saved).entered _ _⟩
  have eq := mirror (preflightFor ver) ev.taken ev.request.values (.localSlot 8)
  rw [saved.slot_eq (by decide),requests.rows,stable] at eq
  exact eq

structure FlightInput (lib : Imports S) (ver : Entry) (g : AlgebraArgs)
    (tx n : Nat) (origin : Heap) : Prop where
  degree : SixthDegree origin
  helper : ∀ m, Before lib (algebraFor ver) 29 origin m →
    ∃ root ptr, tx ≠ root ∧ HelperAt ver 2 n root ptr m
  small : n < 64
  positive : 0 < g.rows.length
  short : g.rows.length < 2^64
  unit : UnitRequests g.rows
  stable : value push (.vector g.rows) = .vector g.rows

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
