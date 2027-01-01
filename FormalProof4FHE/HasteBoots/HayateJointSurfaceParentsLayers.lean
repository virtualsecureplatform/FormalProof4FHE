module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsObserver
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsStdWrites

@[expose] public section
/-! Show that installed row and preflight methods leave the later host calls intact. -/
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
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}
variable {rows views : List Datum} {decl : Nat}

open Erasure (Base Annotation instrument)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
variable {radix : Radix} {other : Other}

def untouchedByScans (i j : Nat) :=
  !Scratch.middle i j && (StdLib.site i j).isNone && !early i j

theorem slice_separate (site : sliceFn i j = some decl) : untouchedByScans i j = true := by
  unfold sliceFn at site
  split at site <;> first | contradiction | rfl

def scans (radix : Radix) (other : Other) (table : Router α T) :=
  Middle.install (Prelude.install radix other table)

theorem untouched_response (free : untouchedByScans i j = true)
    (run : ((scans radix other table).imports obj setup w).foreign i j start mem req =
      some (ans,stop)) : (table.imports obj setup w).foreign i j start mem req =
      some (ans,stop) := by
  simp [untouchedByScans] at free
  simpa only [Router.imports,scans,Middle.install,StdLib.install,Prelude.install,
    free.1.1,free.1.2,free.2,Bool.false_eq_true,ite_false] using run

theorem middle_empty (hit : Scratch.middle i j = true) (active : monitored i = true)
    (ok : Scratch.writesOnly i j mem xs cs) : cs = [] := by
  have none : Scratch.receiver i j = none := by
    unfold Scratch.middle at hit
    split at hit <;> first | contradiction | rfl
  cases cs with
  | nil => rfl
  | cons c cs =>
    obtain ⟨d,some,_⟩ := ok c List.mem_cons_self
    rw [none] at some
    contradiction

theorem standard_response (hit : StdLib.site i j = some decl)
    (mon : monitored i = true) (issued : Issued i j mem req)
    (run : ((scans radix other table).imports obj setup w).foreign i j start mem req =
      some (ans,stop)) : validWrites i j mem req ans := by
  have miss : Scratch.middle i j ≠ true := by
    intro h
    rw [Middle.disjoint h] at hit
    contradiction
  obtain ⟨tag,response⟩ := (scans radix other table).handles.response _ _ _ _ _ _ _ run
  simp only [scans,Middle.install,ite_eq_right miss,StdLib.install,hit] at response
  cases call : req.func <;> rw [call] at response <;> try cases response
  rename_i f
  by_cases eq : f = decl
  · subst decl
    exact standard_writes hit mon issued
      ((Middle.installed _).realizes (scans radix other table).handles _ _ _ _ _ _ _ _ hit call run)
  simp [eq] at response
  cases response

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
