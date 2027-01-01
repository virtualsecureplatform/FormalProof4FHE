module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceProvenance

@[expose] public section
/-! Attach the actual visited MIR frames to both projected role calls and transport their row checks to the public proof. -/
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

open HayateRustVerifiers (role packet gates)
open HayateRustRoles (singleGate keySlot)
open HayateRustAccepted (submitted)
open HayateRustEntry (Entry)
open HayateLocations (Version)
variable {kind : Entry} {b' : Bool} {version : Version}

def Ordered (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (i : Nat) (a : Call α) (x y : S) :=
  ∃ log, Origin lib pick entry i a x y log ∧ HayateRustFlow.Follows (library i).plan log

theorem role_origin
    (run : Run library m (Blocks.tracked lib pick entry fx) (.body (role b' kind)) a x y) :
    Ordered lib pick entry (role b' kind) a x y := by
  have top : role b' kind < count := by cases b' <;> cases kind <;> decide
  have other : role b' kind ≠ rootId entry.api := by
    cases b' <;> cases kind <;> cases entry.api <;> decide
  cases run with
  | frame _ lines _ region path _ _ _ =>
    refine ⟨lines,region _ top rfl other,(library (role b' kind)).certified ?_⟩
    exact HayateRustCalls.accepts_widen (fun e h => (List.mem_filter.mp h).1) path

/-- The forwarded public call and the nested switch trace determine
successful raw frames for the two verifier roles on the same packet. -/
theorem Checks.callees (ok : Checks lib pick entry m fx) (clean : DropSafe lib.cleanup)
    (primitive : m.primitive (library (rootId entry.api)).name entry.call)
    (pass : returned lib entry) (pub : Rotation m (entry.call.arg 0)) :
    ∃ e : Trace α S, e.Accepted m (Blocks.tracked lib pick entry fx) entry.api
      entry.call entry.start entry.stop ∧
      (Ordered lib pick entry (role true entry.api.kind) e.left.call
        e.left.start entry.stop) ∧
      ∃ final, Ordered lib pick entry (role false entry.api.kind) e.right.call
        e.right.start final := by
  obtain ⟨u,z,c,pre,front,prepared,args,rot⟩ := launch (ok.recorded clean primitive pass)
  obtain ⟨l,lc,lz,left,last⟩ := role_run (b := true) (k := entry.api.kind)
    (fun _ => pub _ args.parameters) rot
  obtain ⟨v,d,ret,hand,keyRun,done⟩ := handed last
  obtain ⟨q,qd,qs,right,afterKey⟩ := role_run (b := false) (k := entry.api.kind)
    (by simp) keyRun
  obtain ⟨exit,retired⟩ := key_return afterKey
  rw [← lc,← lz] at front
  rw [← lc] at prepared args
  rw [← qd] at hand
  refine ⟨⟨u,l,q,ret,exit,v⟩,
    ⟨pre,front,prepared,args,left,hand,qs,right,retired,done⟩,?_,v,?_⟩
  · dsimp only
    rw [lc,lz]
    exact role_origin rot
  dsimp only
  rw [qd,qs]
  exact role_origin keyRun

def Fused (data : HayateRustCalls.Value α) (pref : Bool) (n : Nat) :=
  let coeff := data.get (if pref then 2 else 1)
  let borrows := (data.get 5).get 0
  ∀ j < n, (coeff.get j).len = 17 ∧ ((data.get 3).get j).len = 2048 ∧
    (borrows.get j).len = (borrows.get 0).len

def Switch (data : HayateRustCalls.Value α) (n : Nat) :=
  let borrows := (data.get 3).get 0
  ∀ j < n, ((data.get 0).get j).len = 14 ∧ (borrows.get j).len = (borrows.get 0).len

def Outer (a : Call α) :=
  ((a.arg 3).get 2).len = (a.arg 2).len ∧ ((a.arg 3).get 3).len = (a.arg 2).len ∧
    (((a.arg 3).get 5).get 0).len = (a.arg 2).len

def Rows (i : Nat) (a : Call α) :=
  (i = fused.id → Fused (a.arg 3) false (a.arg 2).len) ∧
  (i = prefixed.id → Outer a → Fused (a.arg 3) true (a.arg 2).len) ∧
  (i = keyBatch.id → Switch (a.arg 6) (a.arg 3).len)

theorem Rows.main {f : Span α S} (valid : f.Valid m fx true kind)
    (many : singleGate kind = false) (sizes : Rows (role true kind) f.call) :
    Fused (packet true f.call) (prefixed kind) (gates true kind f.call) := by
  cases kind
  · contradiction
  · exact sizes.1 rfl
  have cm := valid.commitments many
  exact sizes.2.1 rfl ⟨cm.1,valid.accumulators many,cm.2⟩

theorem Rows.key (many : singleGate kind = false) (sizes : Rows (role false kind) a) :
    Switch (packet false a) (gates false kind a) := by
  cases kind <;> first | contradiction | exact sizes.2.2 rfl

theorem Checks.inside (ok : Checks lib pick entry m fx) (clean : DropSafe lib.cleanup)
    (primitive : m.primitive (library (rootId entry.api)).name entry.call)
    (pass : returned lib entry)
    (pub : Public m (entry.call.arg 0) (entry.call.arg 1)) (adapt : Adaptation m)
    (reg : Registered entry.api version k (entry.call.arg 2))
    (rows : ∀ i a x y, Ordered lib pick entry i a x y → Rows i a) :
    Manifest.PerGate entry.api (entry.call.arg 3) k := by
  obtain ⟨e,run,rot,_,key⟩ := ok.callees clean primitive pass pub.lift
  obtain ⟨first,last⟩ := run.counts pub adapt reg
  intro many j hj
  have one := Rows.main run.rotation many (rows _ _ _ _ rot)
  have two := Rows.key many (rows _ _ _ _ key)
  rw [run.packets.1,first] at one
  rw [run.packets.2,last] at two
  obtain ⟨cs,ac,br⟩ := one j hj
  exact ⟨cs,ac,br,two j hj⟩

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
