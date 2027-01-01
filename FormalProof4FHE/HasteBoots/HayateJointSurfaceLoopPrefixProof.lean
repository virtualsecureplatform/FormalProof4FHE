module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopPreflight

@[expose] public section
/-! The v17 scan needs just its entry data. First-row indexing and all closure captures follow. -/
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

theorem PrefixEntry.borrowStart (initial : PrefixEntry a ps) (trace : Trace prefixed.id ps)
    (pos : At prefixed.id ps 99 n mem) :
    ∃ root cfg, PrefixData a root cfg mem := by
  obtain ⟨mid,prior,test⟩ := trace.prior prefixed_back pos (src := 97) rfl (by decide) rfl
  obtain ⟨start,st,pred⟩ := trace.prior prefixed_back prior (src := 96) rfl (by decide) rfl
  obtain ⟨root,cfg,db,iterator⟩ := initial.second trace st
  obtain ⟨preserve,b⟩ := pred.inspect (d := 103) (fn := 570) rfl rfl rfl
    (it := 105) (tag := 389) (cap := cfg) (keep := preBase)
    (prefixed_fiAny db.config) db.acc iterator rfl db.accBound (by decide) (by decide)
  have ok : Kept preBase mid mem := by
    refine test.keeps 103 rfl ?_
    rw [←overwrite b]
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  exact ⟨root,cfg,db.kept (preserve.trans ok)⟩

theorem PrefixEntry.third (initial : PrefixEntry a ps) (trace : Trace prefixed.id ps)
    (pos : At prefixed.id ps 103 n mem) :
    ∃ root, Matrix mem (prefixBorrow root) (borrows a) ∧
      mem (.localSlot 114) = .bits ((borrows a).get 0).len ∧
      mem (.localSlot 120) = StdLib.iterator (prefixBorrow root) (borrows a).len 0 := by
  obtain ⟨m,seen,mk⟩ := trace.prior prefixed_back pos (src := 102) rfl (by decide) rfl
  obtain ⟨base,atBase,view⟩ := trace.prior prefixed_back seen (src := 101) rfl (by decide) rfl
  obtain ⟨mid,prior,len⟩ := trace.prior prefixed_back atBase (src := 100) rfl (by decide) rfl
  obtain ⟨start,st,ix⟩ := trace.prior prefixed_back prior (src := 99) rfl (by decide) rfl
  obtain ⟨root,cfg,db⟩ := initial.borrowStart trace st
  obtain ⟨h₀,p,row,_⟩ := ix.index (d := 116) (fn := 156) rfl rfl rfl
    (prefixed_indexZero db.proof) db.br (by decide)
  obtain ⟨h₁,width⟩ := len.length (d := 114) (fn := 86) rfl rfl rfl
    (prefixed_width p) row (by decide)
  have ready := db.kept (h₀.trans h₁)
  obtain ⟨keep,pointer⟩ := view.sliceView (d := 122) (fn := 194) rfl rfl rfl
    (prefixed_borrow ready.proof) ready.br (by decide)
  obtain ⟨h,iter⟩ := mk.iterator (d := 120) (fn := 568) rfl rfl (fun _ _ => rfl)
    (prefixed_brIt pointer) (by decide)
  have safe := keep.trans h
  exact ⟨root,ready.br.kept safe,(safe.slot_eq (by decide)).trans width.1,iter⟩

theorem borrowBound (width : mem (.localSlot 114) = .bits n) :
    StdLib.bound (taken prefixed.id 103 mem) (.root (.localSlot 114)) 571 = some n := by
  have eq := (prefixed_brAny (mem := mem)).saved.slot_eq (d := 114) (by decide)
  rw [StdLib.bound,Addr.load,eq,width]
  rfl

theorem Trace.valid (trace : Trace i ps) {pre rest : List (Passage S)}
    (eq : ps = pre ++ p :: rest) : ∃ h cleanup, p.Valid h cleanup i := by
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := trace.ran
  exact ⟨_,_,(at_tail run eq).1⟩

theorem PrefixEntry.inputs (initial : PrefixEntry a ps) (trace : Trace prefixed.id ps) :
    Inputs prefixed.id a ps := by
  intro pre p rest eq
  obtain ⟨h,cleanup,ok⟩ := trace.valid eq
  constructor
  · unfold fixedAt
    split <;> first | contradiction | exact True.intro
  intro r ev
  have seen : At prefixed.id ps p.number (indexAt (countWith prefixed.id) pre) p.mem :=
    ⟨pre,p,rest,eq,rfl,rfl,rfl⟩
  by_cases co : p.number = 91
  · rw [co] at seen ⊢
    obtain ⟨root,cfg,db,iterator⟩ := initial.first trace seen
    have wire := prefixed_coAny (mem := p.mem)
    exact wire.captured ok co ev (db.co.capture (it := 97) (tag := 388) (keep := preBase)
      (cap := .root (.localSlot 48)) wire iterator rfl db.coBound)
  by_cases acc : p.number = 96
  · rw [acc] at seen ⊢
    obtain ⟨root,cfg,db,iterator⟩ := initial.second trace seen
    have wire := prefixed_fiAny db.config
    exact wire.captured ok acc ev (db.acc.capture (it := 105) (tag := 389) (keep := preBase)
      (cap := cfg) wire iterator rfl db.accBound)
  by_cases br : p.number = 103
  · rw [br] at seen ⊢
    obtain ⟨root,mat,n,iterator⟩ := initial.third trace seen
    have wire := prefixed_brAny (mem := p.mem)
    exact wire.captured ok br ev (mat.capture (it := 120) (tag := 390) (keep := preFixed)
      (cap := .root (.localSlot 114)) wire iterator rfl (borrowBound n))
  simp only [operandsAt,prefixed.id]
  split <;> first | contradiction | exact True.intro

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
