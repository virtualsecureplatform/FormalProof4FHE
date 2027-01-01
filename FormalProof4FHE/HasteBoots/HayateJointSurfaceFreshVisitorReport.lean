module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorCount

@[expose] public section
/-! A callback at block four creates a single journal entry with the actual Rust receipt. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
open HayateRustMir (events Tick SiteRef Callee)
open HayateRustFlow (Follows Event)
open HayateRustSimulation (events_append)
open HayateRustCalls (Call)
variable {D α : Type} {mark : D} {labelOf : Passage S → D}
    {ref : SiteRef} {flag : Bool} {a : Call α}
    {pick : Decode α S} {entry : Input α S}
def Visitor.referenceAt : SiteRef := ⟨1,0,8⟩

def Visitor.reportAt (i j : Nat) : Option Callee := do
  let raw ← source i j
  let .call inv .. := raw.exit | none
  return mode i j inv

theorem Visitor.reported (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (here : p.number = 4) (mark : D) :
    ∃ ev, p.event = some ev ∧ FixedArgs g.method 4 p.mem p.middle ev.request.values ∧
      Loop.Wiring.Kept [1,4,7] p.mem ev.taken ∧
      ∃ flag, Tick.call referenceAt flag mark ∈ p.notes g.method mark := by
  have sig : reportAt g.method 4 = some (.result referenceAt) := by cases g <;> rfl
  simp only [reportAt,←here,valid.hit,Option.bind_eq_bind,Option.bind_some] at sig
  have call := valid.called
  cases event : p.event with
  | none =>
    rw [event] at call
    have no := call.absent.1
    cases endOp : p.raw.exit <;> rw [endOp] at no sig <;> contradiction
  | some ev =>
    rw [event] at call
    obtain ⟨⟨_,_,exit⟩,inv⟩ := call.visible
    simp only [exit,pure,Option.some.injEq] at sig
    have check := g.dispatch
    simp only [nestedAt,←here,valid.hit,Option.any_some,nestedBlock,exit,Bool.and_eq_true] at check
    obtain ⟨body,⟨⟨fixed,args⟩,_⟩,_⟩ := check
    obtain ⟨ops,kept⟩ := fixed_args valid.hit exit valid.localRun inv.prepared fixed args
    refine ⟨ev,rfl,here ▸ ops,here ▸ (locals_kept valid.localRun body).trans kept,
      MachineCode.label .result ev.answer.value,?_⟩
    rw [Passage.notes,List.mem_append,List.mem_append]
    left
    right
    rw [Passage.operation,event,emitted,sig]
    exact List.mem_singleton_self _

theorem event_in_journal (hit : Tick.call ref flag mark ∈ p.notes i mark) :
    (⟨ref.letter,flag,mark⟩ : Event D) ∈ events (p.notes i mark) :=
  List.mem_flatMap.mpr ⟨_,hit,List.mem_cons_self⟩

theorem Visitor.notes (valid : p.Valid (handler lib fuel depth) lib.cleanup g.method)
    (here : p.number = 4) (mark : D) :
    ∃ flag, events (p.notes g.method mark) = [⟨1,flag,mark⟩] := by
  obtain ⟨_,_,_,_,b,hit⟩ := reported valid here mark
  have seen := event_in_journal hit
  rcases sparse_events (valid.sparse g.edges_valid.1 mark) with none | ⟨_,_,_,eq⟩
  · rw [none] at seen
    cases seen
  rw [eq,List.mem_singleton] at seen
  exact ⟨b,by rw [eq,←seen]; rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
