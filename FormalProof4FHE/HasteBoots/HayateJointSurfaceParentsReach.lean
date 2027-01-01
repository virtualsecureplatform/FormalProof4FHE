module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsCatalog

@[expose] public section
/-! Propagate physical entry invariants over the actual call tree. -/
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

/-- The actual run up to the block that prepares a nested call. -/
def Before (lib : Imports S) (i j : Nat) (m₀ mem : Heap) :=
  ∃ fuel depth post y x ps n, Execution (handler lib fuel depth) lib.cleanup i post y
    (some 0) m₀ x ps ∧ Wiring.At i ps j n mem

def Sends (i j k : Nat) (mem m₁ : Heap) :=
  ∃ raw inv d u middle req taken, source i j = some raw ∧ raw.exit = .call inv d u ∧
    localSteps raw.body mem = some middle ∧ prepare middle inv = some (req,taken) ∧
    req.values.length = (sourceBody k).arity ∧ m₁ = enter k taken req.values

def Nested (lib : Imports S) (i j k : Nat) (m₀ m₁ : Heap) :=
  ∃ mem, Before lib i j m₀ mem ∧ Sends i j k mem m₁

theorem Before.walk {back : Incoming} (prior : Before lib i j m₀ mem)
    (cert : Prelude.certified i back = true) (top : i < count)
    (chain : Prelude.links back pcs.reverse j = true) :
    Walk lib i pcs m₀ mem := by
  obtain ⟨_,_,_,_,_,_,_,ran,seen⟩ := prior
  simpa only [List.reverse_reverse] using backward cert top chain ran seen

/-- Establish a physical memory property of every reachable frame, including
all repeated calls and recursive invocations. -/
theorem invariant
    (first : P entry.api.id (Port.entered entry.api entry.gates entry.heap))
    (step : ∀ i j k m₀ m₁, i < count → allowed i j k = true → Nested lib i j k m₀ m₁ →
      P i m₀ → P k m₁)
    (ok : Reach lib pick entry i x mem xs ans y a) :
    i < count ∧ P i (enter i mem xs) := by
  induction ok with
  | first =>
    exact ⟨by cases entry.api <;> decide,first⟩
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path seen
      called link event ih =>
    obtain ⟨top,prev⟩ := ih
    obtain ⟨pre,rest,eq⟩ := List.mem_iff_append.mp seen
    have valid := (at_tail path eq).1
    obtain ⟨ev',hit,recorded,_⟩ := valid.real top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,called'⟩ := got.visible
    have coded := coherent top valid.hit term
    obtain ⟨result,small,_,arity⟩ := private_call coded called'.prepared
      (reports coded recorded) link
    have target := (resolved i p.number called'.prepared).symm.trans result
    refine ⟨small,step i p.number k _ _ top (permitted top valid.hit term target)
      ⟨p.mem,?_,?_⟩ prev⟩
    · exact ⟨_,_,_,_,_,_,indexAt (countWith i) pre,path,pre,p,rest,eq,rfl,rfl,rfl⟩
    · exact ⟨_,_,_,_,_,_,_,valid.hit,term,valid.localRun,called'.prepared,arity,rfl⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
