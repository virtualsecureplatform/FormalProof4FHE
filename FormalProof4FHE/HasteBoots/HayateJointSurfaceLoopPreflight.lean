module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopCaptured

@[expose] public section
/-! Recover the first two v17 slice iterators from the single entry to the prefix scan. -/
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

open HayateRustCalls (Value)
variable {data : Value α} {fn : Nat} {rows : List (List Datum)}

variable {cfg root : Addr}

def columns (addr : Addr) := Addr.field addr (.adt 46 none) 2
def finalAcc (addr : Addr) := Addr.field addr (.adt 46 none) 3
def prefixBorrow (addr : Addr) := borrowAddress 46 5 addr
def ring (addr : Addr) := Addr.field addr (.adt 47 none) 0
def borrows (a : Call α) := ((a.arg 3).get 5).get 0

/-- Only the two original references, the configuration and three
submitted vectors are needed at entry to the v17 scan. -/
structure PrefixData (a : Call α) (root cfg : Addr) (mem : Heap) : Prop where
  proof : mem (.localSlot 4) = .pointer root none
  config : mem (.localSlot 37) = .pointer cfg none
  digits : mem (.localSlot 48) = .bits 8
  outside : Outer cfg
  dimension : (ring cfg).load mem = some (.bits 1024)
  co : Matrix mem (columns root) ((a.arg 3).get 2)
  acc : Matrix mem (finalAcc root) ((a.arg 3).get 3)
  br : Matrix mem (prefixBorrow root) (borrows a)

theorem PrefixData.kept (db : PrefixData a root cfg mem) (h : Kept preBase mem after) :
    PrefixData a root cfg after :=
  ⟨(h.slot_eq (by decide)).trans db.proof,(h.slot_eq (by decide)).trans db.config,
    (h.slot_eq (by decide)).trans db.digits,db.outside,
    (h.load (a₀ := ring cfg) db.outside).trans db.dimension,
    db.co.kept h,db.acc.kept h,db.br.kept h⟩

def PrefixEntry (a : Call α) (ps : List (Passage S)) :=
  ∀ n m, At prefixed.id ps 89 n m → ∃ root cfg, PrefixData a root cfg m

theorem PrefixEntry.first (initial : PrefixEntry a ps) (trace : Trace prefixed.id ps)
    (pos : At prefixed.id ps 91 n mem) :
    ∃ root cfg, PrefixData a root cfg mem ∧
      mem (.localSlot 97) = StdLib.iterator (columns root) ((a.arg 3).get 2).len 0 := by
  obtain ⟨m,seen,mk⟩ := trace.prior prefixed_back pos (src := 90) rfl (by decide) rfl
  obtain ⟨base,atBase,view⟩ := trace.prior prefixed_back seen (src := 89) rfl (by decide) rfl
  obtain ⟨root,cfg,db⟩ := initial _ _ atBase
  obtain ⟨keep,pointer⟩ := view.sliceView (d := 99) (fn := 194) rfl rfl rfl
    (prefixed_columns db.proof) db.co (by decide)
  obtain ⟨h,iter⟩ := mk.iterator (d := 97) (fn := 568) rfl rfl (fun _ _ => rfl)
    (prefixed_coIt pointer) (by decide)
  exact ⟨root,cfg,db.kept (keep.trans h),iter⟩

theorem PrefixData.coBound (db : PrefixData a root cfg mem) :
    StdLib.bound (taken prefixed.id 91 mem) (.root (.localSlot 48)) 569 = some 17 := by
  have eq := (prefixed_coAny (mem := mem)).saved.slot_eq (d := 48) (by decide)
  rw [StdLib.bound,Addr.load,eq,db.digits]
  rfl

theorem PrefixEntry.second (initial : PrefixEntry a ps) (trace : Trace prefixed.id ps)
    (pos : At prefixed.id ps 96 n mem) :
    ∃ root cfg, PrefixData a root cfg mem ∧
      mem (.localSlot 105) = StdLib.iterator (finalAcc root) ((a.arg 3).get 3).len 0 := by
  obtain ⟨m,seen,mk⟩ := trace.prior prefixed_back pos (src := 95) rfl (by decide) rfl
  obtain ⟨base,atBase,view⟩ := trace.prior prefixed_back seen (src := 94) rfl (by decide) rfl
  obtain ⟨mid,prior,test⟩ := trace.prior prefixed_back atBase (src := 92) rfl (by decide) rfl
  obtain ⟨beginAt,st,pred⟩ := trace.prior prefixed_back prior (src := 91) rfl (by decide) rfl
  obtain ⟨root,cfg,db,iterator⟩ := initial.first trace st
  obtain ⟨preserve,b⟩ := pred.inspect (d := 95) (fn := 569) rfl rfl rfl
    (it := 97) (tag := 388) (cap := .root (.localSlot 48)) (keep := preBase)
    prefixed_coAny db.co iterator rfl db.coBound (by decide) (by decide)
  have ok : Kept preBase mid base := by
    refine test.keeps 95 rfl ?_
    rw [←overwrite b]
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  have ready := db.kept (preserve.trans ok)
  obtain ⟨keep,pointer⟩ := view.sliceView (d := 107) (fn := 178) rfl rfl rfl
    (prefixed_final ready.proof) ready.acc (by decide)
  obtain ⟨h,iter⟩ := mk.iterator (d := 105) (fn := 401) rfl rfl (fun _ _ => rfl)
    (prefixed_fiIt pointer) (by decide)
  exact ⟨root,cfg,ready.kept (keep.trans h),iter⟩

theorem PrefixData.accBound (db : PrefixData a root cfg mem) :
    StdLib.bound (taken prefixed.id 96 mem) cfg 570 = some 2048 := by
  have eq := (prefixed_fiAny db.config).saved.load (a₀ := ring cfg) db.outside
  rw [StdLib.bound,show (Addr.field cfg (.adt 47 none) 0).load (taken prefixed.id 96 mem) =
      some (.bits 1024) from eq.trans db.dimension]
  rfl

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
