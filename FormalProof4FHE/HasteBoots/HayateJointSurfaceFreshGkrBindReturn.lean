module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBindLanes

@[expose] public section
/-! Derive the exact pair returned by each successful Rust tuple-binding frame. -/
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

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

def geometryPair (n : Nat) := Datum.tuple [.bits n,.bits 8]
def bindResult (n : Nat) := okValue 1117 (geometryPair n)

theorem BindState.returned (st : BindState ver n ℓ ptr n 8 mem)
    (calls : BindGeometry lib ver) (run : AcceptsFrom lib (bindFor ver) post 75 mem) :
    post (.localSlot 0) = bindResult n := by
  have rej := bind_errors ver calls.clean
  obtain ⟨m₁,p,r⟩ := rej.walk (pcs := bindReturn) run (bind_return_path ver).1
  have slots := calls.live st.helper p (keep := bindKeep) (by decide) (by decide)
    (bind_return_path ver).2
  have here := st.held slots
  apply fixed_step (test := fun m => m (.localSlot 0) = bindResult n)
    (r.terminal rej.top (by cases ver <;> decide +kernel))
  intro _ _ _
  rw [←overwrite here.num.1,←overwrite here.lanes.1]
  cases ver <;> exact ⟨_,_,rfl,rfl⟩

theorem BindGeometry.result (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr origin) (degree : SixthDegree origin) (small : n < 64)
    (run : AcceptsFrom lib (bindFor ver) post 0 origin) :
    post (.localSlot 0) = bindResult n := by
  obtain ⟨_,_,_,st,word,run⟩ := calls.operands view degree run
  obtain ⟨_,st,word,run⟩ := st.read_depth calls small word run
  obtain ⟨_,st,run⟩ := st.read_width calls word run
  exact st.returned calls run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
