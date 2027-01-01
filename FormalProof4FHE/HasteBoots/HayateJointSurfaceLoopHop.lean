module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopPreserved

@[expose] public section
/-! Retain the current row across the key input checks, including the private preflight frame. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

/-- A returning path whose ordinary calls respect the reviewed memory
footprint. The setting of the imported methods is fixed for the run. -/
def Path (i : Nat) (ps : List (Passage S)) :=
  ∃ (lib : Imports S), ∃ fuel depth post y mem x, StdLib.Realizes lib ∧ Protected lib ∧
    Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps

theorem Path.trace (path : Path i ps) (top : i < count) : Trace i ps := by
  obtain ⟨lib,fuel,depth,post,y,mem,x,std,_,run⟩ := path
  exact ⟨top,lib,fuel,depth,post,y,mem,x,std,run⟩

def Hop (i j dst : Nat) (mem after : Heap) :=
  ∃ (S : Type) (lib : Imports S) (p : Passage S), ∃ fuel depth,
    StdLib.Realizes lib ∧ Protected lib ∧ p.Valid (handler lib fuel depth) lib.cleanup i ∧
      p.number = j ∧ p.next = some dst ∧ p.mem = mem ∧ p.after = after

theorem Hop.transfer (tr : Hop i j dst mem after) : Transfer i j dst mem after := by
  obtain ⟨S,lib,p,fuel,depth,std,_,valid,rfl,step,rfl,rfl⟩ := tr
  exact ⟨S,lib,_,p,std,valid,rfl,step,rfl,rfl⟩

theorem Hop.kept (tr : Hop i j dst mem after)
    (check : safeAt keep i j = true) : Kept keep mem after := by
  obtain ⟨S,lib,p,fuel,depth,_,safe,valid,rfl,_,rfl,rfl⟩ := tr
  exact block_kept safe valid check

theorem Hop.guarded {pcs : List Nat} (tr : Hop i j dst mem after)
    (cert : pcs.all (safeAt keep i) = true) (member : j ∈ pcs) : Kept keep mem after :=
  tr.kept (List.all_eq_true.mp cert _ member)

theorem splitSteps {n : Nat} (ok : localSteps ss mem = some after) :
    ∃ mid, localSteps (ss.take n) mem = some mid ∧ localSteps (ss.drop n) mid = some after := by
  induction n generalizing ss mem with
  | zero => exact ⟨mem,rfl,ok⟩
  | succ n ih =>
    cases ss with
    | nil => exact ⟨mem,rfl,ok⟩
    | cons st ss =>
      obtain ⟨m,got,rest⟩ := local_steps ok
      obtain ⟨mid,first,last⟩ := ih rest
      exact ⟨mid,by simpa only [List.take_succ_cons,localSteps,got,Option.bind_eq_bind,
        Option.bind_some] using first,last⟩

def startTwo (i j : Nat) (mem : Heap) := do
  let b ← source i j
  localSteps (b.body.take 2) mem

def cleared (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b =>
    (b.body.drop 2).all (operation keep) && finish keep i j b.exit

theorem Hop.after_two (tr : Hop i j dst mem after)
    (check : cleared keep i j = true) (started : startTwo i j mem = some m₀) :
    Kept keep m₀ after := by
  obtain ⟨S,lib,p,fuel,depth,_,safe,valid,rfl,_,rfl,rfl⟩ := tr
  obtain ⟨mid,first,last⟩ := splitSteps (n := 2) valid.localRun
  simp only [startTwo,valid.hit,Option.bind_eq_bind,Option.bind_some,first,
    Option.some.injEq] at started
  subst mid
  simp only [cleared,valid.hit,Option.any_some,Bool.and_eq_true] at check
  exact (locals_kept last check.1).trans (finish_kept safe check.2 valid.called valid.leaves)

/-- Block 97 uses the payload of the outer range, then preflights the
key-switch inputs. Only the copied payload survives those calls. -/
theorem Hop.key_counter (tr : Hop keyBatch.id 97 dst mem after)
    (someRow : mem (.localSlot 101) = .data 169 (some 1) [.bits n]) :
    Kept keyState mem after ∧ after (.localSlot 105) = .bits n := by
  let m := replace (replace mem (.localSlot 105) .vacant) (.localSlot 105) (.bits n)
  have first : startTwo keyBatch.id 97 mem = some m := by
    unfold m
    rw [←overwrite someRow]
    rfl
  have saved := tr.after_two (keep := keyBody) rfl first
  have prior : Kept keyState mem m := ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  exact ⟨prior.trans (saved.thin (fun _ h => List.mem_cons_of_mem _ h)),
    (saved.slot_eq (by decide)).trans (root_eq ..)⟩

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
