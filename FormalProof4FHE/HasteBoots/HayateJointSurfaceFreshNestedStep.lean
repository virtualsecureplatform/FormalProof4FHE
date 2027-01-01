module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFixedArgs

@[expose] public section
/-! Expose the arguments, child memory and complete writeback at a statically routed call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
def nestedBlock (i j k : Nat) (keep : List Nat) : BasicBlock → Bool := fun b =>
  b.body.all (operation keep) && match b.exit with
  | .call inv .. => staticTarget inv.func && inv.args.all (allowed keep) &&
    writable keep inv.dest && route i j inv.func == some k
  | _ => false

def nestedAt (keep : List Nat) (i j k : Nat) :=
  (source i j).any (nestedBlock i j k keep)

structure NestedStep (lib : Imports S) (keep : List Nat) (i j k : Nat)
    (mem after mid taken post written : Heap) (xs : List Datum) (ans : Reply) : Prop where
  args : FixedArgs i j mem mid xs
  early : Loop.Wiring.Kept keep mem taken
  sent : Loop.Wiring.Kept keep mid taken
  child : ∃ fuel depth x y, Frame lib fuel depth k x taken xs post ans y
  changes : Updates taken xs post (paths k) ans.changes
  changed : effects taken xs ans.changes = some written
  placed : Loop.Wiring.Kept keep written after

def NestedAt (lib : Imports S) (keep : List Nat) (i j k : Nat) (mem after : Heap) :=
  ∃ mid taken post written xs ans,
    NestedStep lib keep i j k mem after mid taken post written xs ans

theorem nested_exit (good : nestedBlock i j k keep bb = true)
    (hit : source i j = some bb) (term : bb.exit = code)
    (body : localSteps bb.body mem = some mid)
    (obs : Observed (handler lib fuel depth) i j x mid code current y event)
    (leave : HayateRustUllbcExit.leave lib.cleanup false current code = some (pc,after)) :
    NestedAt lib keep i j k mem after := by
  cases obs with
  | localOnly exit no =>
    cases code <;> first | contradiction | simp [nestedBlock,term] at good
  | invoked e d n call =>
    cases leave
    simp only [nestedBlock,term,Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨bodySafe,⟨⟨fixed,args⟩,dest⟩,link⟩ := good
    obtain ⟨ready,before⟩ := fixed_args hit term body call.prepared fixed args
    have actual := call.called
    have same := (HayateRustUllbcCall.prepared call.prepared).1
    rw [handler,MachineCode.dispatch,resolved i j call.prepared,same,link] at actual
    cases depth with
    | zero => contradiction
    | succ t =>
      obtain ⟨out,frame⟩ := child_iff.mp actual
      exact ⟨_,_,_,_,_,_,ready,(locals_kept body bodySafe).trans before,before,
        ⟨_,_,_,_,frame⟩,(reply_iff.mp frame.returned).2,call.changed,write_kept call.placed dest⟩

theorem nested_step (tr : Transition lib i j mem after) (good : nestedAt keep i j k = true) :
    NestedAt lib keep i j k mem after := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := tr
  simp only [nestedAt,ok.hit,Option.any_some] at good
  exact nested_exit good ok.hit rfl ok.localRun ok.called ok.leaves

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
