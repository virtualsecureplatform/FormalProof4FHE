module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopRotating

@[expose] public section
/-! Establish all thirteen explicit invariant steps in the shared key-switch loop. -/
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

set_option maxHeartbeats 9400000 in
theorem SwitchEntry.closed (init : SwitchEntry a ps) :
    Closed keyBatch.id ps switchPlan (keyRules a) := by
  refine ⟨rfl,switchPlan_complete,keyMore_ok,keyGap_ok,
    fun h k => keyCarry.kept h k,fun h k => keyRow.kept h k,?_⟩
  intro e edge
  change e ∈ [(84,88),(88,91),(91,93),(93,94),(94,95),(95,97),(97,99),(124,129),(129,133),(133,139),(139,144),(144,149),(149,153)] at edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro n m after seen hop h
  · change n = 0 at h
    obtain ⟨root,db⟩ := init n m seen
    obtain ⟨safe,p,row,_⟩ := hop.transfer.index (d := 95) (fn := 156) rfl rfl rfl
      (keyBatch_indexZero db.proof) db.br (by decide)
    exact ⟨h,⟨root,db.kept safe⟩,_,p,row⟩
  · change n = 0 ∧ keyFields a m ∧ RowRef m 95 (keyWidth a) at h
    obtain ⟨safe,width⟩ := h.2.2.length (out := 93) (fn := 86) hop rfl rfl rfl
      (keep := keyBase) keyBatch_width (by decide)
    exact ⟨h.1,h.2.1.kept safe,width⟩
  · change n = 0 ∧ keyKnown a m at h
    obtain ⟨_,db⟩ := h.2.1
    obtain ⟨safe,first⟩ := hop.transfer.store (d := 97) (fn := 157)
      (v := StdLib.range 0 (keyCount a)) rfl rfl (keyBatch_init db.gates) rfl (by decide)
    exact ⟨h.1,h.2.kept safe,first⟩
  · change n = 0 ∧ keyKnown a m ∧ m (.localSlot 97) = StdLib.range 0 (keyCount a) at h
    obtain ⟨rfl,data,first⟩ := h
    obtain ⟨safe,range⟩ := hop.start_key first
    exact ⟨data.kept safe,range⟩
  · change keyCarry a n m at h
    obtain ⟨safe,advance⟩ := hop.increment (it := 100) (opt := 101) (keep := keyFixed)
      rfl rfl keyBatch_next h.2 (by decide) (by decide) (by decide)
    exact ⟨h.1.kept safe,advance⟩
  · change keyKnown a m ∧ Advance 100 101 n (keyCount a) m at h
    obtain ⟨safe,someRow,next⟩ := hop.continue_key h.2
    exact ⟨⟨h.1.kept safe,next⟩,someRow⟩
  · change keyCarry a (n+1) m ∧ m (.localSlot 101) = .data 169 (some 1) [.bits n] at h
    obtain ⟨safe,index⟩ := hop.key_counter h.2
    exact ⟨h.1.kept safe,index⟩
  · change keyRow a n m at h
    obtain ⟨_,db⟩ := h.1.1.1
    obtain ⟨safe,p,row,_⟩ := hop.transfer.index (d := 131) (fn := 156) rfl rfl rfl
      (keyBatch_coeff db.proof h.2) db.co (by decide)
    exact ⟨h.kept safe,_,p,row⟩
  · change keyRow a n m ∧ RowRef m 131 ((keyCols a).get n).len at h
    obtain ⟨safe,_⟩ := h.2.length (out := 129) (fn := 86) hop rfl rfl rfl
      (keep := keyBody) keyBatch_coLen (by decide)
    exact h.1.kept safe
  · change keyRow a n m at h
    exact h.kept (hop.guarded keyTest_ok (by decide))
  · change keyRow a n m at h
    obtain ⟨_,db⟩ := h.1.1.1
    obtain ⟨safe,p,row,_⟩ := hop.transfer.index (d := 139) (fn := 156) rfl rfl rfl
      (keyBatch_borrow db.proof h.2) db.br (by decide)
    exact ⟨h.kept safe,_,p,row⟩
  · change keyRow a n m ∧ RowRef m 139 ((keyBorrow a).get n).len at h
    obtain ⟨safe,_⟩ := h.2.length (out := 137) (fn := 86) hop rfl rfl rfl
      (keep := keyBody) keyBatch_brLen (by decide)
    exact h.1.kept safe
  · change keyRow a n m at h
    exact (h.kept (hop.guarded keyTest_ok (by decide))).1

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
