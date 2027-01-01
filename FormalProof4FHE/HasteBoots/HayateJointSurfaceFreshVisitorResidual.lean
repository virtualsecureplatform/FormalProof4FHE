module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorKept

@[expose] public section
/-! The residual branch of each visitor constructs a failed Rust Result. -/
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
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
open HayateRustUllbcExit (leave)
variable {child : Child S}

def isResidual (i j : Nat) (inv : Invocation) : Bool :=
  match inv.dest,inv.func with
  | .slot 0 _,.direct fn _ =>
    match implementation i j (.direct fn),Results.lookup inv.func with
    | none,some (_,.residual ..) => true
    | _,_ => false
  | _,_ => false

def residualBlock (i j : Nat) :=
  (source i j).any fun b => match b.exit with
    | .call inv .. => isResidual i j inv
    | _ => false

theorem residual_call (sig : isResidual i j inv = true)
    (ok : InvocationAt (MachineCode.dispatch lib child) i j x mem inv req taken ans written after y) :
    tagOrBits (after (.localSlot 0)) = some 1 := by
  obtain ⟨arg,_,_,resolved,_⟩ := HayateRustUllbcCall.prepared ok.prepared
  unfold isResidual at sig
  split at sig
  · rename_i slotTy idx name dest func
    rw [func,resolve] at resolved
    have eq := (Prod.mk.inj (Option.some.inj resolved)).1.symm
    split at sig
    · rename_i ident src dst flag other lookup
      have invoked := ok.called
      rw [MachineCode.dispatch,eq,other,arg,lookup] at invoked
      obtain ⟨out,ran,done⟩ := Option.map_eq_some_iff.mp invoked
      obtain ⟨_,_,_,_,_,error⟩ := Results.result_tag ran
      have placed := ok.placed
      rw [dest] at placed
      have store : replace written (.localSlot 0) ans.value = after := Option.some.inj placed
      rw [←store,root_eq,←(Prod.mk.inj done).1]
      exact error
    contradiction
  contradiction

theorem residual_step (tr : Transition lib i j mem after) (sig : residualBlock i j = true) :
    tagOrBits (after (.localSlot 0)) = some 1 := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [residualBlock,valid.hit,Option.any_some] at sig
  cases ev : p.event with
  | none =>
    have empty := valid.called
    rw [ev] at empty
    have no := empty.absent.1
    cases e : p.raw.exit <;> rw [e] at no sig <;> contradiction
  | some r =>
    have visible := valid.called
    rw [ev] at visible
    obtain ⟨⟨_,_,pos⟩,ok⟩ := visible.visible
    rw [pos] at sig
    have leaveEq := valid.leaves
    rw [pos,leave] at leaveEq
    rw [←(Prod.mk.inj (Option.some.inj leaveEq)).2]
    exact residual_call sig ok

theorem Visitor.residual (tr : Transition lib g.method 12 mem after) :
    tagOrBits (after (.localSlot 0)) = some 1 :=
  residual_step tr (by cases g <;> decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
