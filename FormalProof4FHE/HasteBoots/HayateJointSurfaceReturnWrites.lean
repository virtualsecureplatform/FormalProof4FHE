module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceScan

@[expose] public section
/-! Derive receipt safety from the relocated mutable slots and the imported handler's actual reply. -/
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
variable {gs : List Guard} {span : HayateRustRun.Span α S}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcRelocate (push)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path}

/-- A writeback may preserve an existing word or discriminant.
Only a borrowed argument that actually points at a whole local
slot needs to be inspected. Check the value at that relocated address
in the child frame, before exporting any writes. -/
def clear (mem : Heap) (xs : List Datum) (post : Heap) (loans : List Path) :=
  ∀ path ∈ loans, ∀ d, (follow mem xs path).bind Datum.target = some (.root (.localSlot d)) →
    ∀ v, (HayateRustUllbcRelocate.address push (.root (.localSlot d))).load post = some v →
      ∀ n, tagOrBits v = some n → tagOrBits (mem (.localSlot d)) = some n

theorem clear_nil : clear mem xs post [] := by
  intro path h
  cases h

theorem checked (written : Updates mem xs post loans cs) (safe : clear mem xs post loans) :
    Plain mem xs cs := by
  induction written with
  | nil => exact no_writes _ _
  | @cons path c ps cs head _ ih =>
    intro change member d target
    rcases List.mem_cons.mp member with rfl|tail
    · obtain ⟨a,v,ref,got,rfl⟩ := head
      have eq := Option.some.inj (ref.symm.trans target)
      subst a
      have plain := safe path List.mem_cons_self d ref _ got
      cases v with
      | data _ variant _ => cases variant <;> exact plain
      | _ => exact plain
    exact ih (fun p h => safe p (List.mem_cons_of_mem _ h)) change tail d target

theorem frame_writes (frame : Frame lib fuel depth i x mem xs post ans y)
    (safe : clear mem xs post (paths i)) : Plain mem xs ans.changes :=
  checked (reply_iff.mp frame.returned).2 safe

/-- The conditions below are used on the request and heap returned by
Rust operand evaluation. Unused paths need no frame interpretation. -/
structure Changes (lib : Imports S) (fuel depth i : Nat) (p : Passage S) : Prop where
  loan : ∀ ev k d post, p.event = some ev → implementation i p.number ev.request.func = some k →
    depth = d+1 → Frame lib fuel d k p.start ev.taken ev.request.values post ev.answer p.stop →
    clear ev.taken ev.request.values post (paths k)
  foreign : ∀ ev, p.event = some ev → implementation i p.number ev.request.func = none →
    Results.lookup ev.request.invocation.func = none →
    lib.foreign i p.number p.start ev.taken ev.request = some (ev.answer,p.stop) →
    Plain ev.taken ev.request.values ev.answer.changes ∧
      (reference (siteHooks i p.number) = none → p.stop = p.start)

theorem Changes.safe (laws : Changes lib fuel depth i p)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i) : safeReceipt p.event := by
  cases ev : p.event with
  | none => trivial
  | some r =>
    have called := valid.called
    rw [ev] at called
    have actual := called.visible.2.called
    unfold handler dispatch at actual
    split at actual
    · rename_i k eq
      cases depth with
      | zero => contradiction
      | succ d =>
        obtain ⟨post,frame⟩ := child_iff.mp actual
        exact frame_writes frame (laws.loan _ _ _ _ ev eq rfl frame)
    rename_i eq
    split at actual
    · obtain ⟨v,_,out⟩ := Option.map_eq_some_iff.mp actual
      have h := (Prod.mk.inj out).1
      simp only [safeReceipt,← h]
      exact no_writes _ _
    rename_i flag
    exact (laws.foreign _ ev eq flag actual).1

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
