module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPhases

@[expose] public section
/-!
# Execute an entire uninstrumented ULLBC block from phased memory operations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBlock

open HayateRustUllbc HayateRustUllbcHeap HayateRustUllbcPhases
open HayateRustUllbcSchedule (schedule clear perform Group)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcCall (Service invoke)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustMir (Callee)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i k : Nat} {bb : BasicBlock} {mem out : Heap} {inv : Invocation}
    {lib other : Service} {p : Phase} {ps : List Phase}
def act (lib : Service) (mem : Heap) : Action → Option Heap
  | .localStep st => step mem st
  | .inspect _ | .emit => some mem
  | .invoke inv => (invoke lib mem inv).map Prod.snd

def tick (lib : Service) (mem : Heap) (p : Phase) :=
  act lib (clear mem p.dead) p.action

def flush (mem : Heap) (ds : List Nat) : List Phase → Heap
  | [] => clear mem ds
  | _ => mem

def beforeExit (i : Nat) (bb : BasicBlock) (mem : Heap) :=
  let ds := (schedule bb.body).finalDead
  flush mem ds (ending i bb ds)

def call (lib : Service) (mem : Heap) : End → Option Heap
  | .call inv .. => (invoke lib mem inv).map Prod.snd
  | _ => some mem

/-- Execute the source block in order, without any instruction offsets
    or monitoring labels. The partial service supplies only calls
    which have no built-in computation. -/
def run (lib : Service) (cleanup : Dispose) (i : Nat) (bb : BasicBlock)
    (mem : Heap) : Option (Option Nat × Heap) := do
  let after ← bb.body.foldlM step mem
  let done ← call lib after bb.exit
  leave cleanup (checked i) done bb.exit

theorem independent (noCall : ∀ inv, p.action = .invoke inv → False) :
    tick lib mem p = tick other mem p := by
  unfold tick
  cases h : p.action <;> first | rfl | exact (noCall _ h).elim

theorem change_service (late : callsLast (p :: ps)) (more : ps ≠ []) :
    tick lib mem p = tick other mem p :=
  independent (fun _ eq => more (late.1 _ eq))
theorem locals (lib : Service) (mem : Heap) (gs : List Group) :
    (gs.map localStep).foldlM (tick lib) mem = gs.foldlM perform mem := by
  induction gs generalizing mem with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.foldlM_cons,List.foldlM_cons]
    change (perform mem g).bind _ = _
    cases perform mem g with
    | none => rfl
    | some next => exact ih next

theorem invoked (lib : Service) (mem : Heap) (ds : List Nat) (inv : Invocation) (f : Callee) :
    ((invocation ds inv f).foldlM (tick lib) mem).map
        (fun after => flush after ds (invocation ds inv f)) =
      (invoke lib (clear mem ds) inv).map Prod.snd := by
  cases f <;>
    change (((invoke lib (clear mem ds) inv).map Prod.snd).bind some).map id = _ <;>
    cases invoke lib (clear mem ds) inv <;> rfl

theorem finish (lib : Service) (i : Nat) (bb : BasicBlock) (mem : Heap) (ds : List Nat) :
    ((ending i bb ds).foldlM (tick lib) mem).map
        (fun after => flush after ds (ending i bb ds)) =
      call lib (clear mem ds) bb.exit := by
  unfold ending
  cases bb.exit with
  | call inv _ _ => exact invoked _ _ _ _ _
  | ret => cases HayateRustSource.siteHooks i bb.number <;> rfl
  | _ => rfl
theorem same (i : Nat) (bb : BasicBlock) (lib : Service) (mem : Heap) :
    ((phases i bb).foldlM (tick lib) mem).map (beforeExit i bb) =
      (bb.body.foldlM step mem).bind (fun after => call lib after bb.exit) := by
  rw [← HayateRustUllbcSchedule.complete]
  unfold phases HayateRustUllbcSchedule.run
  dsimp only
  rw [List.foldlM_append,locals]
  cases (schedule bb.body).groups.foldlM perform mem with
  | none => rfl
  | some after => exact finish lib i bb after _

theorem executed (cleanup : Dispose)
    (ok : (phases i bb).foldlM (tick lib) mem = some out) :
    run lib cleanup i bb mem =
      leave cleanup (checked i) (beforeExit i bb out) bb.exit := by
  have eval := same i bb lib mem
  rw [ok,Option.map_some] at eval
  unfold run
  rw [← bind_assoc]
  change ((bb.body.foldlM step mem).bind _).bind _ = _
  rw [← eval]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBlock
