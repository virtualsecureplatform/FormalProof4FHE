module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopOperands

@[expose] public section
/-! Preflight correspondence stated only on the argument heap and the fixed setup words. -/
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

open StdLib (InRange Vector Captured Realizes)

def countWith (i : Nat) : Diagram :=
  if i = fused.id then rotation else if i = keyBatch.id then switching else prefixScan

/-- Inputs captured immediately after moves, before the host returns. -/
def operandsAt (a : Call α) (j i pc : Nat) (mem : Heap) (xs : List Datum) : Prop :=
  let r := a.arg 3
  let b := (r.get 5).get 0
  let k := a.arg 6
  match i,pc with
  | 6,85 => InRange mem xs j (a.arg 2).len
  | 6,90 => Vector mem xs ((r.get 1).get j).len
  | 6,103 => Vector mem xs ((r.get 3).get j).len
  | 6,119 => Vector mem xs (b.get j).len
  | 20,94 => InRange mem xs j (a.arg 3).len
  | 20,129 => Vector mem xs ((k.get 0).get j).len
  | 20,144 => Vector mem xs (((k.get 3).get 0).get j).len
  | 7,91 => Captured mem xs 569 (r.get 2) 17
  | 7,96 => Captured mem xs 570 (r.get 3) 2048
  | 7,103 => Captured mem xs 571 b (b.get 0).len
  | _,_ => True

def fixedAt (a : Call α) (i pc : Nat) (mem : Heap) : Prop :=
  match i,pc with
  | 6,93 => Word mem 68 8
  | 6,107 => HayateRustUllbcHeap.read (ringMemory mem) ringField = some (.bits 1024)
  | 6,122 => Word mem 87 ((((a.arg 3).get 5).get 0).get 0).len
  | 20,133 => Word mem 47 13
  | 20,149 => Word mem 93 ((((a.arg 6).get 3).get 0).get 0).len
  | _,_ => True

def Inputs (i : Nat) (a : Call α) (ps : List (Passage S)) :=
  ∀ pre p rest, ps = pre ++ p :: rest →
    fixedAt a i p.number p.mem ∧
    ∀ r, p.event = some r →
      operandsAt a (indexAt (countWith i) pre) i p.number r.taken r.request.values

variable {fn : Nat} {pre rest : List (Passage S)} {back : Incoming}

structure Source (i : Nat) (back : Incoming) (dst src d fn : Nat) : Prop where
  origin : back dst = some src
  nz : dst ≠ 0
  step : paid (countWith i) ((countWith i).action src dst) = 0
  symbol : producer i src = some (d,fn)
  label : StdLib.site i src = some fn

theorem fetched (standard : Realizes lib)
    (cert : uniqueFrom i back = true) (top : i < count)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps)
    (reads : Inputs i a ps) (eq : ps = pre ++ p :: rest)
    (here : p.number = dst) (s : Source i back dst src d fn) :
    ∃ m args ans, operandsAt a (indexAt (countWith i) pre) i src m args ∧
      StdLib.apply fn m args = some ans ∧ p.mem (.localSlot d) = ans.value := by
  obtain ⟨init,q,loc,ok,whereAt,heap,same⟩ :=
    earlier cert s.origin s.nz s.step run top eq here
  obtain ⟨r,event,name,got,_,value⟩ := produced s.symbol ok whereAt
  have operands := (reads _ _ _ loc).2 r event
  rw [whereAt] at operands
  rw [same,←heap]
  exact ⟨r.taken,r.request.values,r.answer,operands,standard _ _ _ _ _ _ _ _ s.label name got,value⟩

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
