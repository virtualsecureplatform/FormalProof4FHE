module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchWindows

@[expose] public section
/-! Check initialization, successful Result branching and final collection return in the query visitor. -/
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
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
variable {acc target : List Datum} {todo : List (List Datum)} {vs : List Datum}
    {step : Passage (State α T)} {path : List (Passage (State α T))}
/-- Both matrix visitors allocate a vector, then push each callback's output.
The rotation loop has a different return type. -/
structure RowMethods (machine : Imports (State α T)) (g : Visitor) : Prop where
  vector : g ≠ .rotation
  empty : ReadOnlyAt machine g.method 0 emptySources
  push : Records machine g.method 11 (quietEdit pushQueries)

variable {g : Visitor}

theorem RowMethods.empty_queries (methods : RowMethods machine g)
    (tr : Transition machine g.method 0 mem after) : after (.localSlot 5) = .vector [] := by
  obtain ⟨_,_,_,valid,num,rfl,rfl⟩ := tr
  obtain ⟨ev,call,_⟩ := read_only_call methods.empty valid num (d := 5) (fn := 489) (by
      have vector := methods.vector
      cases g <;> first | contradiction | rfl)
  exact call.stored.trans (Option.some.inj call.value).symm

def queryControl (vs : List Datum) := okValue 591 (.vector vs)

theorem query_branch (vector : g ≠ .rotation) (tr : Transition lib g.method 7 mem after)
    (std : ReadOnly lib) (reply : mem (.localSlot 15) = queryRowReply vs) :
    SavedSlots [5,12] mem after ∧ after (.localSlot 14) = queryControl vs := by
  refine ⟨tr.kept std (by cases g <;> first | contradiction | decide +kernel),tr.observed ?_⟩
  intro _ _ _
  rw [←overwrite reply]
  cases g <;> first | contradiction | rfl

theorem query_continues (vector : g ≠ .rotation) (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (site : p.number = 10) (control : p.mem (.localSlot 14) = queryControl vs) :
    p.next = some 11 := by
  have shape : (source g.method 10).any (fun b => quiet b.exit) = true := by cases g <;> rfl
  simp only [←site,valid.hit,Option.any_some] at shape
  have selected : (plainStep lib.cleanup g.method 10 p.mem).map Prod.fst = some (some 11) := by
    rw [←overwrite control]
    cases g <;> first | contradiction | rfl
  simpa only [plainStep,←site,valid.hit,Option.bind_eq_bind,Option.bind_some,shape,ite_true,
    valid.localRun,←Loop.quiet_frame valid.called shape,valid.leaves,Option.map_some,
    Option.some.injEq] using selected

theorem query_pack (vector : g ≠ .rotation) (tr : Transition lib g.method 5 mem after)
    (buffer : mem (.localSlot 5) = .vector acc) :
    after (.localSlot 0) = okValue 646 (.vector acc) := by
  apply tr.observed
  intro _ _ _
  rw [←overwrite buffer]
  cases g <;> first | contradiction | rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
