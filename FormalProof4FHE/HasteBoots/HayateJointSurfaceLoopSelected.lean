module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopComplete

@[expose] public section
/-! Scope the scan to the two role frames for the submitted proof. -/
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

open HayateRustVerifiers (role packet gates)
open HayateRustRoles (keySlot)
open HayateRustAccepted (submitted)
open HayateRustCalls (Value)
open Wiring (StartData)
open Wiring.Scratch (Protected)
variable {left : Bool} {proof : Value α}

/-- The two packets passed to the role procedures, with the program
wrapper removed on the wired surface. -/
def part (s : Surface) (proof : Value α) (left : Bool) :=
  let payload := (submitted s proof).get 1
  if left then payload else payload.get (keySlot s.kind)

/-- A successful frame whose arguments agree with the chosen submission
and the registered gate count. -/
structure Selected (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (k : Nat) (left : Bool) (fuel depth : Nat) (x : S) (mem : Heap) (xs : List Datum)
    (post : Heap) (ans : Reply) (y : S) (a : Call α) (ps : List (Passage S)) : Prop where
  visited : VisitedFrame lib pick entry fuel depth (role left entry.api.kind) x mem xs post ans y a ps
  payload : packet left a = part entry.api (entry.call.arg 3) left
  count : gates left entry.api.kind a = k

def Supplied (lib : Imports S) (pick : Decode α S) (entry : Input α S) (k : Nat) :=
  ∀ left fuel depth x mem xs post ans y a ps,
    Selected lib pick entry k left fuel depth x mem xs post ans y a ps →
    StartData (role left entry.api.kind) a ps

theorem Selected.measures (seen : Selected lib pick entry k left fuel depth x mem xs post ans y a ps)
    (initial : Supplied lib pick entry k) (standard : StdLib.Realizes lib) (safe : Protected lib)
    {pre rest : List (Passage S)} (eq : ps = pre ++ p :: rest) :
    Loop.measures (role left entry.api.kind) a pre p := by
  have run := seen.visited.2.2.2
  have reads := (initial _ _ _ _ _ _ _ _ _ _ _ seen).inputs
    ⟨lib,fuel,depth,post,y,_,x,standard,safe,run⟩
  unfold Loop.measures
  generalize role left entry.api.kind = i at reads run ⊢
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact reads.fused standard run eq
  · rintro rfl
    exact reads.prefixed standard run eq
  rintro rfl
  exact reads.keyBatch standard run eq

theorem Supplied.rows (initial : Supplied lib pick entry k)
    (standard : StdLib.Realizes lib) (safe : Protected lib)
    (ord : Ordered lib pick entry (role left entry.api.kind) a x y)
    (payload : packet left a = part entry.api (entry.call.arg 3) left)
    (count : gates left entry.api.kind a = k) : Rows (role left entry.api.kind) a := by
  have info : ∀ fuel depth mem xs post ans ps,
      VisitedFrame lib pick entry fuel depth (role left entry.api.kind) x mem xs post ans y a ps →
      ∀ pre p rest, ps = pre ++ p :: rest → measures (role left entry.api.kind) a pre p := by
    intro fuel depth mem xs post ans ps seen pre p rest eq
    exact Selected.measures ⟨seen,payload,count⟩ initial standard safe eq
  generalize role left entry.api.kind = i at ord info ⊢
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    refine main ord ?_
    intro fuel depth mem xs post ans ps visit pre p rest eq
    exact (info _ _ _ _ _ _ _ visit _ _ _ eq).1 rfl
  · rintro rfl
    refine scanned_rows ord ?_
    intro fuel depth mem xs post ans ps visit pre p rest eq
    exact (info _ _ _ _ _ _ _ visit _ _ _ eq).2.1 rfl
  rintro rfl
  refine key ord ?_
  intro fuel depth mem xs post ans ps visit pre p rest eq
  exact (info _ _ _ _ _ _ _ visit _ _ _ eq).2.2 rfl

theorem Supplied.perGate {v : HayateLocations.Version}
    (initial : Supplied lib pick entry k) (standard : StdLib.Realizes lib) (safe : Protected lib)
    (ok : Checks lib pick entry m fx) (clean : DropSafe lib.cleanup)
    (primitive : m.primitive (library (rootId entry.api)).name entry.call)
    (pass : returned lib entry)
    (pub : Public m (entry.call.arg 0) (entry.call.arg 1)) (adapt : Adaptation m)
    (reg : Registered entry.api v k (entry.call.arg 2)) :
    Manifest.PerGate entry.api (entry.call.arg 3) k := by
  obtain ⟨e,run,rot,_,key⟩ := ok.callees clean primitive pass pub.lift
  obtain ⟨first,last⟩ := run.counts pub adapt reg
  intro many j hj
  have one := Rows.main run.rotation many
    (initial.rows standard safe rot run.packets.1 first)
  have two := Rows.key many
    (initial.rows standard safe key run.packets.2 last)
  rw [run.packets.1,first] at one
  rw [run.packets.2,last] at two
  obtain ⟨cs,ac,br⟩ := one j hj
  exact ⟨cs,ac,br,two j hj⟩

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
