module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceControlPath

@[expose] public section
/-! Check that no comparison, return or empty-trailer event can stand in for a private method. Only a concrete call receipt may do so. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}

def comparisonRef : Option Statement → Option SiteRef
  | some (.ne _ ref) => some ref
  | _ => none

def returnRef : Terminator → Option SiteRef
  | .ret ref => ref
  | _ => none

def trailerRef : Terminator → Option SiteRef
  | .bool _ _ _ ref => ref
  | _ => none

def primitive (i : Nat) : Option SiteRef → Bool
  | none => true
  | some ref => (body (site i ref).target).isNone

def virtualSites (i : Nat) (raw : BasicBlock) :=
  let hook := siteHooks i raw.number
  let final := raw.body.getLast?.bind (lower releaseLayout hook true)
  let last := terminator releaseLayout hook raw.exit
  primitive i (comparisonRef final) && primitive i (returnRef last) &&
    primitive i (trailerRef last)

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 112000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (virtualSites i)) = true := by
  decide +kernel

theorem Passage.Valid.virtuals (ok : p.Valid h cleanup i) (top : i < count) :
    primitive i (comparisonRef (p.raw.body.getLast?.bind
      (lower releaseLayout (siteHooks i p.number) true))) = true ∧
    primitive i (returnRef p.code.endOp) = true ∧
    primitive i (trailerRef p.code.endOp) = true := by
  have valid := List.all_eq_true.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top))
    p.raw (List.mem_of_find?_eq_some ok.hit)
  have term := ok.aligned.exit
  rw [MachineCode.number ok.hit] at term
  simp only [virtualSites,Bool.and_eq_true,MachineCode.number ok.hit,term] at valid
  exact ⟨valid.1.1,valid.1.2,valid.2⟩

theorem no_internal (ext : primitive i (some ref) = true) (priv : (site i ref).target = .body k) :
    False := by
  rw [primitive,priv,body] at ext
  contradiction

theorem generated (event : Tick.call ref flag data ∈ localReports mark hook mem ss) :
    comparisonRef (ss.getLast?.bind (lower releaseLayout hook true)) = some ref := by
  unfold localReports at event
  cases eq : ss.getLast?.bind (lower releaseLayout hook true) with
  | none => rw [eq] at event;cases event
  | some stmt =>
    rw [eq] at event
    cases stmt <;> simp only [comparison,List.mem_singleton,List.not_mem_nil] at event
    cases event
    rfl

theorem on_return
    (event : Tick.call ref flag data ∈ emitted mark i j term none) :
    returnRef term = some ref := by
  cases term with
  | ret ref =>
    cases ref with
    | none => cases event
    | some _ =>
      rw [emitted,List.mem_singleton] at event
      cases event
      rfl
  | _ => cases event

theorem on_exit
    (event : Tick.call ref flag data ∈ leaveReports i b pc mem mark) :
    trailerRef b.endOp = some ref := by
  unfold leaveReports at event
  rcases List.mem_append.mp event with tests|event
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp tests
    contradiction
  cases e : b.endOp with
  | bool d u v hook =>
    rw [e,closing] at event
    split at event
    · cases hook with
      | none => cases event
      | some h =>
        rw [markers,List.mem_singleton] at event
        cases event
        rfl
    cases event
  | _ => rw [e] at event;cases event

theorem Passage.Valid.real (ok : p.Valid h cleanup i) (top : i < count)
    (privateSite : (site i ref).target = .body k)
    (visit : Tick.call ref flag data ∈ p.notes i mark) :
    ∃ ev, p.event = some ev ∧
      record ev.answer.value (mode i p.number ev.inv) = some (ref,flag) ∧ data = mark := by
  obtain ⟨compare,ret,exit⟩ := ok.virtuals top
  rw [notes,List.mem_append,List.mem_append] at visit
  rcases visit with (localStep | event) | final
  · rw [generated localStep] at compare
    exact (no_internal compare privateSite).elim
  · unfold operation at event
    cases e : p.event with
    | none =>
      rw [e] at event
      rw [on_return event] at ret
      exact (no_internal ret privateSite).elim
    | some ev =>
      rw [e,emitted,callReports] at event
      split at event
      · rename_i r pass eq
        rw [List.mem_singleton] at event
        cases event
        exact ⟨ev,rfl,eq,rfl⟩
      cases event
  rw [on_exit final] at exit
  exact (no_internal exit privateSite).elim

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
