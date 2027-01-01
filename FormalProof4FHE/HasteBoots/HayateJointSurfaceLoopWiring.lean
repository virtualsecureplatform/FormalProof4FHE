module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopRouter

@[expose] public section
/-! Track allocations, globals and selected live locals across actual argument moves. -/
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

/-- No addresses into the current invocation's locals. -/
def Outer (addr : Addr) := ∀ d, HayateRustUllbcEffects.base addr ≠ some (.localSlot d)

/-- A call site is free to use its scratch slots. Its allocations, globals
and the specified live locals are the same at both ends. -/
structure Kept (keep : List Nat) (mem after : Heap) : Prop where
  allocations : ∀ d, after (.allocation d) = mem (.allocation d)
  globals : ∀ d, after (.global d) = mem (.global d)
  locals : keep.map (fun d => after (.localSlot d)) = keep.map (fun d => mem (.localSlot d))

theorem Kept.slot_eq (h : Kept keep mem after) (k : d ∈ keep) :
    after (.localSlot d) = mem (.localSlot d) :=
  (List.map_inj_left.mp h.locals) _ k

theorem Kept.trans (h : Kept keep mem after) (g : Kept keep after post) :
    Kept keep mem post :=
  ⟨fun d => (g.allocations d).trans (h.allocations d),
   fun d => (g.globals d).trans (h.globals d),g.locals.trans h.locals⟩

theorem Kept.thin {other : List Nat} (h : Kept keep mem after) (ok : other ⊆ keep) :
    Kept other mem after :=
  ⟨h.allocations,h.globals,List.map_inj_left.mpr fun _ k => h.slot_eq (ok k)⟩

theorem Kept.write (h : Kept keep mem after) (v : Datum) (different : d ∉ keep) :
    Kept keep mem (replace after (.localSlot d) v) := by
  refine ⟨fun j => (away (by simp)).trans (h.allocations j),
    fun j => (away (by simp)).trans (h.globals j),List.map_inj_left.mpr ?_⟩
  intro n k
  have ne : n ≠ d := by rintro rfl;exact different k
  exact (away (by simp [ne])).trans (h.slot_eq k)

theorem Kept.load (h : Kept keep mem after) (outside : Outer a₀) :
    a₀.load after = a₀.load mem := by
  induction a₀ with
  | root base =>
    cases base with
    | localSlot d => exact False.elim (outside d rfl)
    | global d => rw [Addr.load,Addr.load,h.globals]
    | allocation d => rw [Addr.load,Addr.load,h.allocations]
  | staticText => rfl
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih =>
    rw [Addr.load,Addr.load,ih outside]

/-- Evaluate every local operation and each argument move before calling
the service. Keep the resulting heap so the proof can check aliasing. -/
def front (i j : Nat) (mem : Heap) : Option (List Datum × Heap) := do
  let b ← source i j
  let .call inv .. := b.exit | none
  let (req,taken) ← prepare (← localSteps b.body mem) inv
  return (req.values,taken)

def taken (i j : Nat) (mem : Heap) := ((front i j mem).getD ([],mem)).2

structure Wired (i j : Nat) (mem : Heap) (args : List Datum) (keep : List Nat) : Prop where
  args_eq : front i j mem = some (args,taken i j mem)
  saved : Kept keep mem (taken i j mem)

theorem Wired.live (wired : Wired i j p.mem xs keep) (ok : p.Valid h cleanup i)
    (loc : p.number = j) (ev : p.event = some receipt) :
    receipt.request.values = xs ∧ Kept keep p.mem receipt.taken := by
  have call := ok.called
  rw [ev] at call
  obtain ⟨⟨_,_,kind⟩,inv⟩ := call.visible
  have arg := wired.args_eq
  subst j
  simp only [front,ok.hit,Option.bind_eq_bind,Option.bind_some,kind,ok.localRun,
    inv.prepared,pure,Option.some.injEq,Prod.mk.injEq] at arg
  exact ⟨arg.1,arg.2.symm ▸ wired.saved⟩

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
