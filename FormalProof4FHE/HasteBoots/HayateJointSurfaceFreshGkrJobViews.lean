module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobsBuilt

@[expose] public section
/-! Follow requests and linear forms through both Rust slice loans before the lookup -/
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
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
variable {total : List Datum → List Datum → Nat → Option Bool}

variable {canon : List Datum → Option (List Datum)} {pack : Addr} {req : Request}
variable {make : JobBuilder} {js : JobSite} {reqs forms : List Datum}

def JobSite.jobSlots (js : JobSite) := [js.row,js.linear]

theorem JobValues.saved
    (data : JobValues js reqs forms mem) (save : SavedSlots js.jobSlots mem after) :
    JobValues js reqs forms after :=
  ⟨(save.slot_eq List.mem_cons_self).trans data.rows,
    (save.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans data.forms⟩

theorem JobValues.borrowed
    (data : JobValues js reqs forms mem) (calls : JobMethods lib make js)
    (step : Transition lib js.outer js.borrowPC mem after) :
    JobValues js reqs forms after ∧ after (.localSlot js.rowPtr) = localView js.row reqs := by
  obtain ⟨m,ev,call⟩ := pure_step (d := js.rowPtr) (fn := 372) step calls.rows (by cases js <;> rfl)
  have ptr : m (.localSlot (js.rowPtr+1)) = localPointer js.row := by
    apply call.ops.set (idx := if js.stacked then 19 else 6) (len := 2)
      (by cases js <;> rfl)
    intro _
    cases js <;> rfl
  have sent := (call.moved 0 (js.rowPtr+1) (by cases js <;> rfl)).trans (congrArg some ptr)
  have live := ((call.saved js.jobSlots (by cases js <;> rfl)).slot_eq List.mem_cons_self).trans
    data.rows
  exact ⟨data.saved (call.kept (by cases js <;> rfl) (by cases js <;> decide)),
    call.view_at sent (factor_load live)⟩

def JobSite.pairInputs (js : JobSite) (rs fs : List Datum) (m : Heap) :=
  JobValues js rs fs m ∧
    m (.localSlot (js.rowPtr-1)) = localView js.row rs ∧
    m (.localSlot js.linearPtr) = localView js.linear fs

theorem JobValues.reborrow
    (data : JobValues js reqs forms mem) (calls : JobMethods lib make js)
    (view : mem (.localSlot js.rowPtr) = localView js.row reqs)
    (step : Transition lib js.outer js.formsPC mem after) :
    js.pairInputs reqs forms after := by
  obtain ⟨m,ev,call⟩ := pure_step (d := js.linearPtr) (fn := 373) step calls.forms
    (by cases js <;> rfl)
  have ptr : m (.localSlot (js.linearPtr+1)) = localPointer js.linear :=
    call.ops.set (idx := 6) (len := 2) (by cases js <;> rfl) (by intro;cases js <;> rfl)
  have sent := (call.moved 0 (js.linearPtr+1) (by cases js <;> rfl)).trans (congrArg some ptr)
  have live := ((call.saved js.jobSlots (by cases js <;> rfl)).slot_eq
    (List.mem_cons_of_mem _ List.mem_cons_self)).trans data.forms
  have read : m (.localSlot (js.rowPtr-1)) = localView js.row reqs := by
    cases js
    · exact call.ops.slice (lo := 0) (a := 19645) (b := 19642) (c := 533) (e := 19644) view rfl rfl
    · exact call.ops.slice (lo := 0) (a := 19644) (b := 19642) (c := 533) (e := 19643) view rfl rfl
    · exact call.ops.slice (lo := 0) (a := 22402) (b := 19642) (c := 533) (e := 22401) view rfl rfl
    · exact call.ops.slice (lo := 0) (a := 22400) (b := 19642) (c := 533) (e := 55185) view rfl rfl
  have save := call.after_locals (keep := [js.rowPtr-1]) (by cases js <;> rfl)
    (by cases js <;> decide)
  exact ⟨data.saved (call.kept (by cases js <;> rfl) (by cases js <;> decide)),
    (save.slot_eq List.mem_cons_self).trans read,call.view_at sent (factor_load live)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
