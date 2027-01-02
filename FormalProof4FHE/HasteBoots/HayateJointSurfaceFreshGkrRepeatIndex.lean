module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatEntry

@[expose] public section
/-! Recover the indexed top pair from successful nested array projections. -/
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
def pairLoad (dst offset : Nat) :=
  HayateRustUllbc.Step.assign (.slot dst 534)
    (.use (.copy (.index (.index (.deref (.slot 5 57613) 31297)
      (.copy 24 533) 1466) (.fixed offset 533) 534)) true)

theorem top_projection
    (ref : mem (.localSlot 5) = endView ptr top)
    (pos : mem (.localSlot 24) = .bits n)
    (data : ptr.load mem = some (.vector top)) (dst offset : Nat) :
    step mem (pairLoad dst offset) = do
      let x ← top[n]?.bind Datum.present
      let row ← x.elements
      let a ← (← row[offset]?).present
      return replace mem (.localSlot dst) a := by
  have addr : HayateRustUllbcHeap.address mem (.index (.index (.deref (.slot 5 57613) 31297)
      (.copy 24 533) 1466) (.fixed offset 533) 534) =
      some ((sliceEntry ptr top n).element offset) := by
    rw [HayateRustUllbcHeap.address,slice_entry_address ref pos]
    rfl
  simp only [pairLoad,MachineCode.step,MachineCode.evaluate,HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,
    HayateRustUllbcHeap.read,addr,Option.bind_eq_bind,Option.bind_some]
  rw [Addr.load,slice_entry_load data]
  cases top[n]?.bind Datum.present with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases x.elements with
    | none => rfl
    | some row =>
      simp only [Option.bind_some]
      cases row[offset]? with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases v.present <;> rfl

theorem RepeatState.in_range
    (st : RepeatState ra idx seen mem)
    (pos : mem (.localSlot 24) = .bits seen.length)
    (ran : Resumes lib 82 post y (some 15) mem x) :
    seen.length < ra.top.length := by
  obtain ⟨last,ops⟩ := ran.locals
  obtain ⟨m,keep,_,run⟩ := front_suffix (off := 2) (keep := [5,24]) ops (by decide +kernel)
  have code : ∃ rest, localSteps (pairLoad 22 0 :: rest) m = some last := by
    exact ⟨(((source 82 15).map HayateRustUllbc.BasicBlock.body).getD []).drop 3,run⟩
  obtain ⟨_,ok⟩ := code
  have ref := (keep.slot_eq (by decide)).trans st.top
  have index₀ := (keep.slot_eq (by decide)).trans pos
  rw [localSteps,top_projection ref index₀ (st.evals.saved keep).read] at ok
  by_contra h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ok
  cases ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
