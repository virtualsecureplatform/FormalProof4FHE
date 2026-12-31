module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceChildren

@[expose] public section
/-! Local obligations for translating heap values and emitted operands. A private site requires only a representation of the argument and return data. Its child execution is recovered from the stack. -/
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

/-- The fields describe the interface between a concrete frame and the
abstract values used by the typed circuit and transcript contracts. -/
structure View (α S : Type) where
  represents : Nat → S → Heap → List Datum → Reply → S → Call α → Prop
  decode : Nat → Call α → Passage S → Call α
  invariant : Nat → Call α → S → Option Nat → Heap → S → Journal α → List (Line α S) → Prop

namespace View
variable (view : View α S)

def point (i : Nat) (a : Call α) (p : Passage S) : HayateRustRun.Span α S :=
  ⟨view.decode i a p,p.start,p.stop⟩

def requests (m : Model α) (fx : Effects α S) (p : Passage S) : Invoke α S
  | .foreign name, c, x, y => m.primitive name c ∧ fx.leaf name c x y
  | .body k, c, x, y => x = p.start ∧ y = p.stop ∧
    ∀ ev, p.event = some ev →
      view.represents k x ev.taken ev.request.values ev.answer y c

def validBlock (m : Model α) (fx : Effects α S) (i : Nat) (a : Call α)
    (base : S) (p : Passage S) :=
  ∀ reg log, view.invariant i a base (some p.number) p.mem p.start reg log →
    let ticks := p.notes i (view.point i a p)
    safeReceipt p.event ∧ ∃ reg',
      Execute (methods i) m a (view.requests m fx p) reg p.start ticks p.stop reg' ∧
      view.invariant i a base p.next p.after p.stop reg' (log ++ events ticks)

structure Local (lib : Imports S) (m : Model α) (fx : Effects α S) : Prop where
  cleanup : DropSafe lib.cleanup
  enter : ∀ fuel depth i x mem xs post ans y a,
    Frame lib fuel depth i x mem xs post ans y → passed i post →
    view.represents i x mem xs ans y a →
    view.invariant i a x (some 0) (MachineCode.enter i mem xs) x (fun _ => none) []
  advance : ∀ fuel depth i a base p, i < count →
    Passage.Valid p (handler lib fuel depth) lib.cleanup i → view.validBlock m fx i a base p
  finish : ∀ fuel depth i x mem xs post ans y a reg log,
    Frame lib fuel depth i x mem xs post ans y → passed i post →
    view.represents i x mem xs ans y a → view.invariant i a x none post y reg log →
    m.primitive (library i).name a ∧ fx.region (library i) a x y log

end View

theorem extend (left : Execute code m a invoke₁ reg x instr y reg')
    (right : Execute code m a invoke₁ reg' y instr' z reg'') :
    Execute code m a invoke₁ reg x (instr ++ instr') z reg'' := by
  induction left with
  | done => exact right
  | test ready holds _ ih => exact .test ready holds (ih right)
  | passed args child _ ih => exact .passed args child (ih right)
  | failed ref c _ ih => exact .failed ref c (ih right)

theorem transfer (exec : Execute code m a invoke₁ reg x instr y reg')
    (step : ∀ ref data, Tick.call ref true data ∈ instr →
      invoke₁ (code.sites ref.letter).target data.call data.start data.stop →
      invoke₂ (code.sites ref.letter).target data.call data.start data.stop) :
    Execute code m a invoke₂ reg x instr y reg' := by
  induction exec with
  | done => exact .done _ _
  | test ready holds _ ih =>
    exact .test ready holds (ih fun ref data mem => step ref data (List.mem_cons_of_mem _ mem))
  | passed args child _ ih =>
    exact .passed args (step _ _ List.mem_cons_self child)
      (ih fun ref data mem => step ref data (List.mem_cons_of_mem _ mem))
  | failed ref c _ ih =>
    exact .failed ref c (ih fun ref data mem => step ref data (List.mem_cons_of_mem _ mem))

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
