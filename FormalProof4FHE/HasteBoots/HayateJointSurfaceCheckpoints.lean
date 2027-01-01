module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRoleFrames

@[expose] public section
/-! Recover an actual visited passage from a mandatory event in the role plan and its unique source location. -/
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
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
variable {pick : Decode α S} {entry : Input α S}

variable {letter target : Nat}

def stamp : Hook → Option Nat
  | .visit ref | .call ref | .predicate ref | .comparison ref | .result ref | .trailer ref =>
      some ref.letter
  | _ => none

theorem marked (valid : p.Valid h cleanup i) (top : i < count)
    (seen : Tick.call ref flag data ∈ p.notes i mark) :
    stamp (siteHooks i p.number) = some ref.letter := by
  rw [Passage.notes, List.mem_append,List.mem_append] at seen
  rcases seen with (lhs | mid) | rhs
  · rw [local_site lhs]; rfl
  · rcases op_site valid top mid with active | active
    · cases hook : siteHooks i p.number <;> rw [hook] at active <;>
        first | contradiction | cases active; rfl
    rw [active]; rfl
  rw [Passage.controls,leaveReports,List.mem_append] at rhs
  rcases rhs with test | final
  · obtain ⟨_,_,bad⟩ := List.mem_map.mp test
    contradiction
  rw [last_site valid final]; rfl

theorem block_at (run : Execution h cleanup i post y pc mem x ps) (seen : p ∈ ps) :
    p.Valid h cleanup i := by
  induction run with
  | done => contradiction
  | cons valid _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact valid
    exact ih later

def uniqueBlock (i letter target : Nat) :=
  (methods i).blocks.all fun b =>
    stamp (siteHooks i b.number) != some letter || b.number == target

theorem locate (run : Execution h cleanup i post y pc mem x ps) (top : i < count)
    (pin : uniqueBlock i letter target = true)
    {points : Passage S → D} (seen : Tick.call ref flag data ∈ journal i points ps)
    (eq : ref.letter = letter) : ∃ p ∈ ps, p.number = target := by
  obtain ⟨p,hp,occ⟩ := List.mem_flatMap.mp seen
  have valid := block_at run hp
  have has := marked valid top occ
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have test := List.all_eq_true.mp pin _ (List.mem_of_find?_eq_some valid.project)
  rw [←num,has,eq] at test
  exact ⟨p,hp,by simpa using test⟩

def mustSee (i n letter : Nat) :=
  ((library i).plan[n]?).map (·.must) = some [letter]

def Reached (i target : Nat) (ps : List (Passage S)) :=
  ∃ p ∈ ps, p.number = target ∧ p.code ∈ (methods i).blocks

theorem Ordered.reached (ok : Ordered lib pick entry i a x y)
    (must : mustSee i n letter) (pin : uniqueBlock i letter target = true) :
    ∃ fuel depth mem xs post ans ps,
      VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps ∧
      Reached i target ps := by
  obtain ⟨log,⟨fuel,depth,mem,xs,post,ans,ps,v,rfl⟩,order⟩ := ok
  obtain ⟨stage,hstage,hs⟩ := Option.map_eq_some_iff.mp must
  obtain ⟨l,mem_l,data,calls⟩ := HayateRustCalls.present order stage
    (List.mem_of_getElem? hstage)
  rw [hs,List.mem_singleton] at mem_l
  subst l
  obtain ⟨note,here,ev⟩ := List.mem_flatMap.mp calls
  cases note with
  | test => contradiction
  | call ref flag val =>
    simp only [Tick.events,List.mem_singleton,HayateRustFlow.Event.mk.injEq] at ev
    obtain ⟨p,at_p,found⟩ := locate v.2.2.2 v.2.1.top pin here ev.1.symm
    exact ⟨_,_,_,_,_,_,_,v,p,at_p,found,
      List.mem_of_find?_eq_some (block_at v.2.2.2 at_p).project⟩

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
