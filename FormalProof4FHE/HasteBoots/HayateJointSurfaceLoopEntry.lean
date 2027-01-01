module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopAdvance

@[expose] public section
/-! The setup and borrowed proof data available on entering each range preflight. -/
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

variable {root cfg : Addr} {fn q out : Nat}

def RowRef (mem : Heap) (d n : Nat) :=
  ∃ addr : Addr, mem (.localSlot d) = .pointer addr none ∧ Row mem addr n

theorem RowRef.length (r : RowRef mem q n) (tr : Hop i j dst mem after)
    (pc : producer i j = some (out,fn)) (label : StdLib.site i j = some fn)
    (kind : StdLib.apply fn = StdLib.length)
    (wire : ∀ {a₀ : Addr}, mem (.localSlot q) = .pointer a₀ none →
      Wired i j mem [.pointer a₀ none] keep)
    (diff : out ∉ keep) :
    Kept keep mem after ∧ Word after out n := by
  obtain ⟨ptr,slot,row⟩ := r
  exact tr.transfer.length pc label kind (wire slot) row diff

theorem RowRef.arguments (r : RowRef p.mem q n)
    (wire : ∀ {a₀ : Addr}, p.mem (.localSlot q) = .pointer a₀ none →
      Wired i j p.mem [.pointer a₀ none] keep)
    (ok : p.Valid h cleanup i) (loc : p.number = j) (ev : p.event = some receipt) :
    StdLib.Vector receipt.taken receipt.request.values n := by
  obtain ⟨ptr,slot,row⟩ := r
  exact row.arguments (wire slot) ok loc ev

theorem older (h : Kept (d :: keep) mem after) : Kept keep mem after :=
  h.thin (fun _ k => List.mem_cons_of_mem _ k)

theorem word_kept (h : Kept keep mem after) (ok : Word mem d n) (member : d ∈ keep) :
    Word after d n :=
  ⟨(h.slot_eq member).trans ok.1,ok.2⟩

def rotCols (a : Call α) := (a.arg 3).get 1
def rotAcc (a : Call α) := (a.arg 3).get 3
def rotCount (a : Call α) := (a.arg 2).len
def rotWidth (a : Call α) := ((borrows a).get 0).len

structure RotationData (a : Call α) (root cfg : Addr) (mem : Heap) : Prop where
  proof : mem (.localSlot 4) = .pointer root none
  gates : mem (.localSlot 11) = .bits (rotCount a)
  config : mem (.localSlot 57) = .pointer cfg none
  digits : Word mem 68 8
  outside : Outer cfg
  dimension : (ring cfg).load mem = some (.bits 1024)
  co : Matrix mem (.field root (.adt 45 none) 1) (rotCols a)
  acc : Matrix mem (.field root (.adt 45 none) 3) (rotAcc a)
  br : Matrix mem (borrowAddress 45 5 root) (borrows a)

theorem RotationData.kept (db : RotationData a root cfg mem) (h : Kept rotBase mem after) :
    RotationData a root cfg after :=
  ⟨(h.slot_eq (by decide)).trans db.proof,(h.slot_eq (by decide)).trans db.gates,
    (h.slot_eq (by decide)).trans db.config,word_kept h db.digits (by decide),
    db.outside,(h.load (a₀ := ring cfg) db.outside).trans db.dimension,
    db.co.kept h,db.acc.kept h,db.br.kept h⟩

theorem RotationData.ring (db : RotationData a root cfg mem) :
    HayateRustUllbcHeap.read (ringMemory mem) ringField = some (.bits 1024) := by
  have h : Kept rotBase mem (ringMemory mem) := ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have facts := db.kept h
  simp only [HayateRustUllbcHeap.read,ringField,address,Addr.load,Option.bind_eq_bind,
    Option.bind_some,facts.config,Datum.present,Datum.target]
  exact facts.dimension

def RotationEntry (a : Call α) (ps : List (Passage S)) :=
  ∀ n m, At fused.id ps 79 n m → ∃ root cfg, RotationData a root cfg m

def keyCols (a : Call α) := (a.arg 6).get 0
def keyBorrow (a : Call α) := ((a.arg 6).get 3).get 0
def keyCount (a : Call α) := (a.arg 3).len
def keyWidth (a : Call α) := ((keyBorrow a).get 0).len

structure SwitchData (a : Call α) (root : Addr) (mem : Heap) : Prop where
  proof : mem (.localSlot 7) = .pointer root none
  gates : mem (.localSlot 8) = .bits (keyCount a)
  digits : Word mem 47 13
  co : Matrix mem (.field root (.adt 189 none) 0) (keyCols a)
  br : Matrix mem (borrowAddress 189 3 root) (keyBorrow a)

theorem SwitchData.kept (db : SwitchData a root mem) (h : Kept keyBase mem after) :
    SwitchData a root after :=
  ⟨(h.slot_eq (by decide)).trans db.proof,(h.slot_eq (by decide)).trans db.gates,
    word_kept h db.digits (by decide),db.co.kept h,db.br.kept h⟩

def SwitchEntry (a : Call α) (ps : List (Passage S)) :=
  ∀ n m, At keyBatch.id ps 84 n m → ∃ root, SwitchData a root m

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
