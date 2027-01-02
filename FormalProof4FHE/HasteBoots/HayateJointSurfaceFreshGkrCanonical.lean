module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrFlightMeasure

@[expose] public section
/-! Follow the complete original request slice from entry into canonical_requests -/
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

def canonicalCopy (canon : List Datum → Option (List Datum)) : PureFn := fun m args => do
  let ref ← args[0]?
  let xs ← borrowSlice m ref
  let rows ← canon xs
  let result := okValue 751 (.vector rows)
  if mapsRequests m args result then some result else none

structure CanonicalCalls (lib : Imports S) (i : Nat)
    (canon : List Datum → Option (List Datum)) : Prop where
  initial : ∀ j ∈ 0 :: requestPrelude, ImportAt lib i j false [11]
  map : ReadOnlyAt lib i 7 (canonicalCopy canon)

structure FullRequests (slot : Nat) (rows : List Datum) (m : Heap) : Prop where
  vector : ∃ p, m (.localSlot slot) = endView p rows ∧ OuterRead p (.vector rows) m

theorem FullRequests.kept (start₀ : FullRequests slot rows mem)
    (save : SavedSlots [slot] mem after) : FullRequests slot rows after := by
  obtain ⟨⟨p,ptr,load⟩⟩ := start₀
  exact ⟨p,(save.slot_eq List.mem_cons_self).trans ptr,load.saved save⟩

theorem FullRequests.prepared (start₀ : FullRequests 4 rows origin)
    (clean : lib.cleanup = Parents.discard)
    (calls : CanonicalCalls lib (algebraFor ver) canon)
    (path₀ : Walk lib (algebraFor ver) (0 :: requestPrelude) origin mem) :
    FullRequests 11 rows mem := by
  obtain ⟨_,first,rest⟩ := path₀.uncons
  have held := stable_walk rest clean (fun j h => calls.initial j (List.mem_cons_of_mem _ h))
    (by cases ver <;> rfl)
  refine FullRequests.kept ?_ held
  obtain ⟨⟨p,ptr,load⟩⟩ := start₀
  obtain ⟨m,ops,saved⟩ := ImportAt.exit (calls.initial 0 (by decide)) clean first
    (by cases ver <;> rfl)
  have copy := ops.slice (lo := 68) (dst := 11) (a := 29056) (b := 19642) (c := 533)
    (e := 46642) ptr (by cases ver <;> rfl) (by cases ver <;> rfl)
  have initial := ops.kept (keep := []) (by cases ver <;> rfl)
  exact ⟨p,(saved.slot_eq List.mem_cons_self).trans copy,(load.saved initial).saved saved⟩

theorem FullRequests.canonical (atCall : FullRequests 11 rows mem)
    (calls : CanonicalCalls lib (algebraFor ver) canon)
    (step : Transition lib (algebraFor ver) 7 mem after) :
    ∃ out, canon rows = some out ∧ after (.localSlot 10) = okValue 751 (.vector out) := by
  obtain ⟨⟨p,ptr,load⟩⟩ := atCall
  obtain ⟨m,ev,call⟩ := pure_step (d := 10) (fn := if algebraFor ver = 23 then 1328 else 1711)
    step calls.map (by cases ver <;> rfl)
  have arg := ((call.ops.kept (keep := [11]) (by cases ver <;> rfl)).slot_eq
    List.mem_cons_self).trans ptr
  have sent := (call.moved 0 11 (by cases ver <;> rfl)).trans (congrArg some arg)
  have table : borrowSlice ev.taken (endView p rows) = some rows :=
    vector_view (load.saved (call.saved [] (by cases ver <;> rfl))).read
  have read := call.answer
  simp only [canonicalCopy,sent,table,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨out,run,ok⟩ := Option.bind_eq_some_iff.mp read
  split at ok
  · exact ⟨out,run,call.stored.trans (Option.some.inj ok).symm⟩
  contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
