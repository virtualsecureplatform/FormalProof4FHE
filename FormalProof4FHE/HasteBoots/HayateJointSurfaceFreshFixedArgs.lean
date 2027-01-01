module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeEnds

@[expose] public section
/-! Handle trait and direct targets that take arguments without evaluating a function pointer. -/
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
def staticTarget : HayateRustUllbc.Target → Bool
  | .direct .. | .trait .. => true
  | .indirect .. => false

def moveArg (i j n d : Nat) :=
  (source i j).any fun b => match b.exit with
    | .call inv .. => Parents.comesFrom d inv.args n
    | _ => false

structure FixedArgs (i j : Nat) (mem mid : Heap) (xs : List Datum) : Prop where
  ops : Locals i j mem mid
  moved : ∀ n d, moveArg i j n d = true → xs[n]? = some (mid (.localSlot d))

theorem fixed_args (hit : source i j = some bb) (term : bb.exit = .call inv d n)
    (body : localSteps bb.body mem = some mid) (step : prepare mid inv = some (req,taken))
    (static : staticTarget inv.func = true) (safe : inv.args.all (allowed keep) = true) :
    FixedArgs i j mem mid req.values ∧ Loop.Wiring.Kept keep mid taken := by
  obtain ⟨_,_,current,found,got⟩ := HayateRustUllbcCall.prepared step
  have same : mid = current := by
    cases h : inv.func <;> rw [h] at found static <;> try contradiction
    all_goals exact (Prod.mk.inj (Option.some.inj found)).2
  subst current
  refine ⟨⟨⟨_,hit,body⟩,?_⟩,args_kept got safe⟩
  intro m u ok
  simp only [moveArg,hit,Option.any_some,term] at ok
  exact moved_slot got ok

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
