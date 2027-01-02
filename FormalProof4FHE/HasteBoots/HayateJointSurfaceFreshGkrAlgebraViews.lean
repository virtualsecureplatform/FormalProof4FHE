module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraCounts

@[expose] public section
/-! Read top evaluations and layer records from the same lookup proof. -/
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
variable {g : AlgebraArgs}
theorem AlgebraReady.eval_view
    (st : AlgebraReady g mem) (calls : AlgebraViews lib (algebraFor ver))
    (counts : mem (.localSlot 136) = endView (lookupField g.proof 0) g.mults)
    (step : Transition lib (algebraFor ver) 92 mem after) :
    SavedSlots (132::134::algebraKeep) mem after ∧
      after (.localSlot 135) = endView (lookupField g.proof 0) g.mults ∧
      after (.localSlot 140) = endView (lookupField g.proof 1) g.top := by
  obtain ⟨m,ev,call⟩ := pure_step step calls.evals (d := 140) (fn := 910)
    (by cases ver <;> rfl)
  have ref : m (.localSlot 141) = .pointer (lookupField g.proof 1) none := by
    apply call.ops.extract (lo := 6) (len := 2) st.proof (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have view : m (.localSlot 135) = endView (lookupField g.proof 0) g.mults :=
    call.ops.slice (lo := 0) (a := 46907) (b := 46828) (c := 533) (e := 46906)
      counts (by cases ver <;> rfl) (by cases ver <;> rfl)
  have later := call.after_locals (keep := [135]) (by cases ver <;> rfl) (by decide)
  have sent := (call.moved 0 141 (by cases ver <;> rfl)).trans (congrArg some ref)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (later.slot_eq (by decide)).trans view,call.outer_view sent st.evals (by cases ver <;> rfl)⟩

theorem AlgebraReady.seed_view
    (st : AlgebraReady g mem) (calls : AlgebraViews lib (algebraFor ver))
    (step : Transition lib (algebraFor ver) 100 mem after) :
    SavedSlots (128::algebraKeep) mem after ∧
      after (.localSlot 149) = localPointer 122 ∧
      after (.localSlot 152) = endView (lookupField g.proof 1) g.top := by
  obtain ⟨m,ev,call⟩ := pure_step step calls.seed (d := 152) (fn := 910)
    (by cases ver <;> rfl)
  have ref : m (.localSlot 153) = .pointer (lookupField g.proof 1) none := by
    apply call.ops.extract (lo := 15) (len := 2) st.proof (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have tx : m (.localSlot 149) = localPointer 122 :=
    call.ops.set (idx := 9) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have later := call.after_locals (keep := [149]) (by cases ver <;> rfl) (by decide)
  have sent := (call.moved 0 153 (by cases ver <;> rfl)).trans (congrArg some ref)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (later.slot_eq (by decide)).trans tx,call.outer_view sent st.evals (by cases ver <;> rfl)⟩

theorem AlgebraReady.layers_view
    (st : AlgebraReady g mem) (calls : AlgebraViews lib (algebraFor ver))
    (step : Transition lib (algebraFor ver) 110 mem after) :
    SavedSlots (128::148::algebraKeep) mem after ∧
      after (.localSlot 200) = localPointer 122 ∧
      after (.localSlot 203) = endView (lookupField g.proof 2) g.layers := by
  obtain ⟨m,ev,call⟩ := pure_step step calls.layers (d := 203) (fn := 1356)
    (by cases ver <;> rfl)
  have ref : m (.localSlot 204) = .pointer (lookupField g.proof 2) none := by
    apply call.ops.extract (lo := 8) (len := 2) st.proof (by cases ver <;> rfl)
    intro _ live
    rw [←overwrite live]
    cases ver <;> rfl
  have tx : m (.localSlot 200) = localPointer 122 :=
    call.ops.set (idx := 2) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have later := call.after_locals (keep := [200]) (by cases ver <;> rfl) (by decide)
  have sent := (call.moved 0 204 (by cases ver <;> rfl)).trans (congrArg some ref)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (later.slot_eq (by decide)).trans tx,call.outer_view sent st.layers (by cases ver <;> rfl)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
