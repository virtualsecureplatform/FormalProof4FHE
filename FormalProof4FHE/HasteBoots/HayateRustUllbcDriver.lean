module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExecute

@[expose] public section
/-!
# Execute ULLBC with a stateful library and ordinary Rust return values
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDriver

open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Service Request Reply prepare respond compute)
open HayateRustUllbcStore (write)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcExit (Dispose leave checked success)
open HayateRustUllbcConditions (source)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem out : Heap} {s t : S} {lib : Service} {cleanup : Dispose}
    {i j k fuel gas : Nat} {pc : Option Nat} {inv : Invocation} {bb : BasicBlock}
    {req : Request} {reply : Reply}
/-- Only the current source location, private state, heap and
    evaluated request are available to an external function. -/
abbrev Handler (S : Type) := Nat → Nat → S → Heap → Request → Option (Reply × S)

structure Receipt where
  memory : Heap
  request : Request
  reply : Reply

def Matches (lib : Service) (event : Option Receipt) :=
  ∀ r, event = some r → lib r.memory r.request = some r.reply
/-- Execute a built-in locally. Only an external invocation can
    update the library state. The receipt is an output of this step. -/
def answer (h : Handler S) (i j : Nat) (s : S) (mem : Heap) (req : Request) :
    Option (Reply × S × Option Receipt) := do
  let op ← HayateRustUllbcInput.call req.invocation
  match op with
  | .external _ =>
    let (reply,t) ← h i j s mem req
    return (reply,t,some ⟨mem,req,reply⟩)
  | other =>
    let n ← compute mem other req.values
    return (⟨.bits n,[]⟩,s,none)

def invoke (h : Handler S) (i j : Nat) (s : S) (mem : Heap) (inv : Invocation) :
    Option (Heap × S × Option Receipt) := do
  let (req,current) ← prepare mem inv
  let (reply,t,receipt) ← answer h i j s current req
  let value ← reply.value.present
  let changed ← effects current req.values reply.changes
  let result ← write changed inv.dest value
  return (result,t,receipt)

def call (h : Handler S) (i j : Nat) (s : S) (mem : Heap) :
    End → Option (Heap × S × Option Receipt)
  | .call inv .. => invoke h i j s mem inv
  | _ => some (mem,s,none)

structure Next (S : Type) where
  pc : Option Nat
  heap : Heap
  state : S
  receipt : Option Receipt
/-- A raw block has no register projection, permission check on the
    return discriminant, or supplied list of protocol values. -/
def block (h : Handler S) (cleanup : Dispose) (i : Nat) (bb : BasicBlock)
    (mem : Heap) (s : S) : Option (Next S) := do
  let current ← bb.body.foldlM HayateRustUllbcRvalue.step mem
  let (after,t,receipt) ← call h i bb.number s current bb.exit
  let (next,out) ← leave cleanup false after bb.exit
  return ⟨next,out,t,receipt⟩

/-- Evaluate the actual methods. A Rust Err value is a normal
    return. The caller can examine slot zero of the resulting heap. -/
def run (h : Handler S) (cleanup : Dispose) (i : Nat) :
    Nat → Option Nat → Heap → S → Option (Heap × S)
  | _, none, mem, s => some (mem,s)
  | 0, some _, _, _ => none
  | fuel+1, some j, mem, s => do
    let bb ← source i j
    let next ← block h cleanup i bb mem s
    run h cleanup i fuel next.pc next.heap next.state

variable {h : Handler S}

theorem split (ok : run h cleanup i (fuel+1) (some j) mem s = some (out,t)) :
    ∃ bb next, source i j = some bb ∧ block h cleanup i bb mem s = some next ∧
      run h cleanup i fuel next.pc next.heap next.state = some (out,t) := by
  rw [run] at ok
  obtain ⟨b,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨b,next,hit,step,tail⟩
theorem monotone (ok : run h cleanup i fuel pc mem s = some (out,t)) (le : fuel ≤ gas) :
    run h cleanup i gas pc mem s = some (out,t) := by
  induction fuel generalizing gas pc mem s with
  | zero => cases pc <;> cases ok; rw [run]
  | succ fuel ih =>
    cases pc with
    | none => rw [run]; exact ok
    | some j =>
      cases gas with
      | zero => omega
      | succ gas =>
        obtain ⟨bb,next,hit,step,tail⟩ := split ok
        rw [run,hit]
        simp only [Option.bind_eq_bind,Option.bind_some,step]
        exact ih tail (Nat.le_of_succ_le_succ le)

theorem unique {after : Heap} {u : S}
    (one : run h cleanup i fuel pc mem s = some (out,t))
    (two : run h cleanup i gas pc mem s = some (after,u)) : out = after ∧ t = u := by
  rcases Nat.le_total fuel gas with le | le
  · exact Prod.mk.inj (Option.some.inj ((monotone one le).symm.trans two))
  · exact Prod.mk.inj (Option.some.inj (one.symm.trans (monotone two le)))
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDriver
