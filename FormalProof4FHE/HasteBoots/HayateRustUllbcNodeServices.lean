module
public import FormalProof4FHE.HasteBoots.TranscriptFrame
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDigestAdapters

@[expose] public section
/-!
# Execute the little-endian conversion and digest adapters at their Merkle sites
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeServices

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
abbrev method := internalNode.id
def bytes (idx : Nat) := Datum.array (encode (littleEndian 4 idx))

def convert : List Datum → Option Reply
  | [.bits idx] => if idx < 2^32 then some ⟨bytes idx,[]⟩ else none
  | _ => none

/-- The digest methods are evaluated on the actual post-move heap.
    All other sites retain the original local library. -/
def service (p : Local) (i j : Nat) : Service := fun mem req =>
  match i,j,req.func with
  | 151,2,.direct 2937 => convert req.values
  | 151,11,.direct 1486 | 151,13,.direct 1486 =>
    (view mem req.values).map fun v => ⟨v,[]⟩
  | 137,87,.direct 1795 =>
    (equal mem req.values).map fun v => ⟨v,[]⟩
  | _,_,_ => p.functions i j mem req

def install (p : Local) : Local := {p with functions := service p}

def libraryAt (codec : Codec) (eval : HayateRustUllbcTableServices.Eval) (p : Local)
    (orders : Order S) (read : Read) (env : Handler S) :=
  HayateRustUllbcFixedServices.libraryAt codec eval (install p) orders read env
theorem comparison (vs : List Datum) :
    handler (libraryAt codec eval p orders read env) cleanup fuel depth multiPath.id 87
      s mem ⟨inv,.direct 1795,vs⟩ =
      ((equal mem vs).map (fun v => (⟨v,[]⟩ : Reply))).map (fun v => (v,s)) := by
  have ext : HayateRustUllbcTargets.implementation multiPath.id 87 (.direct 1795) = none := by
    decide +kernel
  have quiet : primary (siteHooks multiPath.id 87) = none := by rfl
  rw [HayateRustUllbcStack.foreign (req := ⟨inv,.direct 1795,vs⟩) ext,
    libraryAt,HayateRustUllbcFixedServices.libraryAt,libraryFor,
    HayateRustUllbcLocalLibrary.reply quiet]
  rfl

theorem compared (ha : a.load mem = some (digest x₀)) (hb : b.load mem = some (digest x₁)) :
    handler (libraryAt codec eval p orders read env) cleanup fuel depth
      multiPath.id 87 s mem ⟨inv,.direct 1795,[.pointer a none,.pointer b none]⟩ =
        some (⟨.bits (decide (x₀ = x₁)).toNat,[]⟩,s) := by
  rw [comparison,HayateRustUllbcDigestAdapters.compared ha hb,Option.map_some,Option.map_some]
  by_cases h : x₀ = x₁
  · subst x₀
    simp only [decide_true]
  simp only [h,decide_false]

def decl : Nat → Nat
  | 0 => 57
  | 2 => 2937
  | 10 | 12 | 14 => 62
  | 11 | 13 => 1486
  | 15 => 64
  | _ => 0

def request (j : Nat) (vs : List Datum) : Request :=
  ⟨site method j,.direct (decl j),vs⟩

def calls : List Nat := [0,2,10,11,12,13,14,15]

def response (read : Read) (j : Nat) (mem : Heap) (vs : List Datum) : Option Reply :=
  match j with
  | 0 => HayateRustUllbcHashState.eval read mem .shake .new vs
  | 2 => convert vs
  | 10 | 12 | 14 => HayateRustUllbcHashState.eval read mem .shake .update vs
  | 11 | 13 => (view mem vs).map fun v => ⟨v,[]⟩
  | 15 => HayateRustUllbcHashState.eval read mem .shake .reset vs
  | _ => none

theorem answering (loc : j ∈ calls) :
    answer (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
        method j s mem (request j vs) =
      (do let (r,t) ← (response read j mem vs).map (fun v => (v,s))
          return (r,t,some ⟨mem,request j vs,r⟩)) := by
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeServices
