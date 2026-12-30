module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackFrame

@[expose] public section
/-!
# Recover all five moved arguments at the Rust table group verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackOperands

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open HayateRustUllbcCallbackFrame
open HayateRustUllbcStackReturn (Returned at_site result)
open HayateRustUllbcExit (leave)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcMirror (Mirror)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
variable {cur : Heap}
def verify : Invocation :=
  ⟨.slot 0 8008,.direct 3111 "pcs::whir::verify_table_group",
    [.move (.slot 4 83848),.move (.slot 5 30710),.move (.slot 6 827),
      .move (.slot 7 827),.move (.slot 8 827)]⟩

theorem term : invokeBlock.exit = .call verify 2 1 := rfl

def values (a b : Address) (len x y k : Nat) : List Datum :=
  [.pointer (twice a) none,.pointer (twice b) (some len),.bits x,.bits y,.bits k]
def moved (host : Heap) (a b : Address) (len x y k : Nat) :=
  let m := final host a b len x y k
  [4,5,6,7,8].foldl (fun prev d => replace prev (.localSlot d) .vacant) m

theorem prepared (host : Heap) (a b : Address) (len x y k : Nat) :
    prepare (final host a b len x y k) verify =
      some (⟨verify,.direct 3111,values a b len x y k⟩,moved host a b len x y k) := by
  rfl
theorem transported (host : Heap) (a b : Address) (len x y k : Nat) :
    Mirror (install host a b len x y) (moved host a b len x y k) := by
  intro root
  refine Eq.trans ?_ (mirror tableCallback.id (install host a b len x y) (args k) root)
  cases root <;> rfl

theorem visible (installed : install host a b len x y = host)
    (body : invokeBlock.body.foldlM step (enter tableCallback.id host (args k)) = some cur)
    (sent : prepare cur verify = some (req,after)) :
    req.values = values a b len x y k ∧ Mirror host after := by
  have exec := evaluated host a b len x y k
  unfold start at exec
  rw [installed,body] at exec
  rw [Option.some.inj exec,prepared] at sent
  cases sent
  have kept := transported host a b len x y k
  rw [installed] at kept
  exact ⟨rfl,kept⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackOperands
