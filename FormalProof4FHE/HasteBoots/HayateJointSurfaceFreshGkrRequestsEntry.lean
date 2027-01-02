module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsCounts

@[expose] public section
/-! Preserve the six repeated-product inputs when the call pushes its source frame. -/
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
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
def requestData (cfg : Datum) (slots : List Datum) :=
  Datum.data 310 none [cfg,.vector slots]

def requestArgs (ta : TopArgs) (idx logical reps : Nat) (rows ms : List Datum) : RepeatArgs :=
  ⟨2*ta.id+1,idx,migrate push (requestPointer ta idx),migrate push (countsPointer ta idx),
    migrate push ta.evals,logical,rows,reps,ms,ta.top⟩

theorem TopInput.repeat_entry
    (input : TopInput ta mem)
    (src : ta.rows[idx]? = some (requestData (configData logical rows reps) slots))
    (mult : ta.mults[idx]? = some (.vector mults))
    (fixed : value push (configData logical rows reps) = configData logical rows reps)
    (preserve : value push (.vector mults) = .vector mults)
    (stable : value push (.vector ta.top) = .vector ta.top)
    (tickets : value push (.vector seen) = .vector seen)
    (request : xs = repeatValues ta idx mults seen)
    (size : xs.length = (sourceBody 82).arity) :
    RepeatInput (requestArgs ta idx logical reps rows mults) (enter 82 mem xs) ∧
      enter 82 mem xs (.localSlot 6) = .vector seen := by
  have cfg : (requestPointer ta idx).load mem = some (configData logical rows reps) := by
    rw [requestPointer,Addr.load,slice_entry_load input.data.read,src]
    rfl
  have counts : (countsPointer ta idx).load mem = some (.vector mults) := by
    rw [countsPointer,slice_entry_load input.mults.read,mult]
    rfl
  refine ⟨⟨?_,?_,?_,?_,?_,
    ⟨outer_enter cfg fixed _ _,push_diff (ptr := requestPointer ta idx) input.data.separate⟩,
    ⟨outer_enter counts preserve _ _,push_diff (ptr := countsPointer ta idx) input.mults.separate⟩,
    ⟨input.evals.toOuterRead.enter stable _ _,push_diff input.evals.separate⟩⟩,?_⟩
  · exact MachineCode.arg (k := 0) (v := allocated ta.id) size (by rw [request];rfl)
  · exact MachineCode.arg (k := 1) (v := .bits idx) size (by rw [request];rfl)
  · exact MachineCode.arg (k := 2) (v := .pointer (requestPointer ta idx) none)
      size (by rw [request];rfl)
  · exact MachineCode.arg (k := 3) (v := endView (countsPointer ta idx) mults)
      size (by rw [request];rfl)
  · exact MachineCode.arg (k := 4) (v := endView ta.evals ta.top) size (by rw [request];rfl)
  rw [MachineCode.arg (k := 5) (v := .vector seen) size (by rw [request];rfl),tickets]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
