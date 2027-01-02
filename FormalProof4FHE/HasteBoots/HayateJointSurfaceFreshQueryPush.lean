module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryWriter

@[expose] public section
/-! Install the batched visitor append with its concrete destination and check the write against the frame guard. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
open Erasure (written)
open Logged (Script Op)
open HayateRustUllbcHeap renaming Address → Addr
open HayateTypedInput (typed marker)
variable {D : Type} {v : D} {label : Bytes} {width n : Nat}
    {start stop : State α T} {respond : List Nat → D}
open HayateRustUllbcHashState (message encode)
open HayateRustUllbcRelocate (value push pop map_eq)
open Loop.Wiring.Prelude (okValue)
variable {compute : PairMethod} {test₀ : DigitTest} {dims : Dimensions}
    {bytes₀ : Option Bytes} {tr ptr tablePtr : Addr} {words : List Datum}
variable {solo : Bool} {data₀ : Option Bytes} {ordinary : Cells.deferred i j = false}
    {hit : reference (siteHooks i j) ≠ none} {rule₀ : serviceRule i j = .binding label}
def pushQueries (mem : Heap) : List Datum → Option Reply
  | [.pointer (.root (.localSlot 5)) none,v] =>
    pushSources mem [.pointer (.root (.localSlot 5)) none,v]
  | _ => none

theorem push_queries_allowed (ok : pushQueries mem xs = some ans) :
    Cells.Admissible mem xs ans.changes ∧
      ans.changes.all (allowedWrite (inKey 64) (reserved 64) mem xs) = true := by
  unfold pushQueries at ok
  split at ok <;> try contradiction
  refine ⟨push_admissible ok,?_⟩
  rw [pushSources] at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> cases ok
  rfl

def pushAt (m : Heap) (q : Request) : ServiceAction α T 64 11 m q :=
  editAction rfl rfl pushQueries (fun ok => (push_queries_allowed ok).1)

theorem records_query_push :
    RecordsMethod obj setup w x (quietEdit pushQueries mem req)
      ((checkChoice (α := α) (pushAt mem req).asChoice).method x) := by
  have fixed : checkChoice (pushAt (α := α) (T := T) mem req).asChoice =
      (pushAt mem req).asChoice := by
    unfold pushAt editAction
    split
    · rfl
    rename_i actual got
    simp only [ServiceAction.asChoice,checkChoice,checkOutput,permittedWrites,
      (push_queries_allowed got).2,ite_true]
  rw [fixed]
  exact records_edit rfl rfl pushQueries (fun ok => (push_queries_allowed ok).1)

theorem link_protected (free : availableRead ad r checker i j = true)
    (scope : scopedFrame i = true) :
    (linkTable radix other ad r reader checker s).select i j x mem req =
      (checkChoice (s.select i j x mem req).asChoice).method x := by
  simp only [availableRead,extraSite,Bool.and_eq_true,Bool.not_eq_true',
    Option.isNone_iff_eq_none] at free
  obtain ⟨⟨⟨⟨⟨⟨⟨base,unused⟩,rows⟩,builds⟩,digits⟩,params⟩,loans⟩,pref⟩ := free
  rw [linkTable,scheduledInputs,ordinary_route base unused]
  simp only [protectedInputs,withLayouts,rows,builds,withStorage,digits,withMethods,params,
    loans,pref,scope,Bool.false_eq_true,ite_false,ite_true]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
