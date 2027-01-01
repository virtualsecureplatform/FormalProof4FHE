module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopSources

@[expose] public section
/-! Recover all five comparisons, two range checks and three slice scans from pre-call data. -/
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

variable {pre rest : List (Passage S)}

theorem Inputs.fused (standard : StdLib.Realizes lib)
    (reads : Inputs fused.id a ps)
    (run : Execution (handler lib fuel depth) lib.cleanup fused.id post y (some 0) mem x ps)
    (eq : ps = pre ++ p :: rest) :
    mainInputs a (indexAt rotation pre) p.number p.mem := by
  refine ⟨?_,?_,?_,?_⟩
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard fused_back (by decide) run reads eq pos fused_from_85
    exact StdLib.InRange.option (mem := m) (xs := args) (j := indexAt rotation pre)
      (n := (a.arg 2).len) op ok atSlot
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard fused_back (by decide) run reads eq pos fused_from_90
    have fixed := (reads _ _ _ eq).1
    rw [pos] at fixed
    exact ⟨fixed,StdLib.Vector.word (mem := m) (xs := args)
      (n := (((a.arg 3).get 1).get (indexAt rotation pre)).len) op ok atSlot⟩
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard fused_back (by decide) run reads eq pos fused_from_103
    have fixed := (reads _ _ _ eq).1
    rw [pos] at fixed
    exact ⟨fixed,StdLib.Vector.word (mem := m) (xs := args)
      (n := (((a.arg 3).get 3).get (indexAt rotation pre)).len) op ok atSlot⟩
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard fused_back (by decide) run reads eq pos fused_from_119
    have fixed := (reads _ _ _ eq).1
    rw [pos] at fixed
    exact ⟨fixed,StdLib.Vector.word (mem := m) (xs := args)
      (n := ((((a.arg 3).get 5).get 0).get (indexAt rotation pre)).len) op ok atSlot⟩

theorem Inputs.keyBatch (standard : StdLib.Realizes lib)
    (reads : Inputs keyBatch.id a ps)
    (run : Execution (handler lib fuel depth) lib.cleanup keyBatch.id post y (some 0) mem x ps)
    (eq : ps = pre ++ p :: rest) :
    keyInputs a (indexAt switching pre) p.number p.mem := by
  refine ⟨?_,?_,?_⟩
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard keyBatch_back (by decide) run reads eq pos keyBatch_from_94
    exact StdLib.InRange.option (mem := m) (xs := args) (j := indexAt switching pre)
      (n := (a.arg 3).len) op ok atSlot
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard keyBatch_back (by decide) run reads eq pos keyBatch_from_129
    have fixed := (reads _ _ _ eq).1
    rw [pos] at fixed
    exact ⟨fixed,StdLib.Vector.word (mem := m) (xs := args)
      (n := (((a.arg 6).get 0).get (indexAt switching pre)).len) op ok atSlot⟩
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard keyBatch_back (by decide) run reads eq pos keyBatch_from_144
    have fixed := (reads _ _ _ eq).1
    rw [pos] at fixed
    exact ⟨fixed,StdLib.Vector.word (mem := m) (xs := args)
      (n := ((((a.arg 6).get 3).get 0).get (indexAt switching pre)).len) op ok atSlot⟩

theorem Inputs.prefixed (standard : StdLib.Realizes lib)
    (reads : Inputs prefixed.id a ps)
    (run : Execution (handler lib fuel depth) lib.cleanup prefixed.id post y (some 0) mem x ps)
    (eq : ps = pre ++ p :: rest) :
    prefixInputs a (indexAt prefixScan pre) p.number p.mem := by
  refine ⟨?_,?_,?_⟩
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard prefixed_back (by decide) run reads eq pos prefixed_from_91
    exact atSlot.trans (StdLib.Captured.boolean (mem := m) (xs := args)
      (fn := 569) (data := ((a.arg 3).get 2)) (w := 17) op ok)
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard prefixed_back (by decide) run reads eq pos prefixed_from_96
    exact atSlot.trans (StdLib.Captured.boolean (mem := m) (xs := args)
      (fn := 570) (data := ((a.arg 3).get 3)) (w := 2048) op ok)
  · intro pos
    obtain ⟨m,args,ans,op,ok,atSlot⟩ :=
      fetched standard prefixed_back (by decide) run reads eq pos prefixed_from_103
    exact atSlot.trans (StdLib.Captured.boolean (mem := m) (xs := args)
      (fn := 571) (data := (((a.arg 3).get 5).get 0)) (w := ((((a.arg 3).get 5).get 0).get 0).len) op ok)

def Live (lib : Imports S) (pick : Decode α S) (entry : Input α S) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps → Inputs i a ps

theorem Live.slots (live : Live lib pick entry) (standard : StdLib.Realizes lib) :
    Slots lib pick entry := by
  intro fuel depth i x mem xs post ans y a ps visit pre p rest eq
  have reads := live _ _ _ _ _ _ _ _ _ _ _ visit
  have run := visit.2.2.2
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact reads.fused standard run eq
  · rintro rfl
    exact reads.prefixed standard run eq
  rintro rfl
  exact reads.keyBatch standard run eq

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
