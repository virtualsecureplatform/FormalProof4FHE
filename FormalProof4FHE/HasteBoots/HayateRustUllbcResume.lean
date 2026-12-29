module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExecute

@[expose] public section
/-!
# Evaluate a single external reply and resume source execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcResume

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustUllbcCall (prepare Reply)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcExecute (invoke run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i j fuel gas : Nat} {pc : Option Nat} {mem after : Heap}
    {lib : Service} {cleanup : Dispose} {a : Call α} {image : Image} {v : Datum}
variable {raw : BasicBlock} {ans : Option Reply}
/-- Evaluate a call site's actual operands before consulting the
    external service. Internal operations still use their built-ins. -/
def reply (lib : Service) (mem : Heap) (e : End) : Option Reply := do
  let .call inv .. := e | none
  let (req,current) ← prepare mem inv
  lib current req

def query (lib : Service) (i j : Nat) (mem : Heap) : Option Reply := do
  let raw ← source i j
  let ready ← raw.body.foldlM step mem
  reply lib ready raw.exit

def fixed (ans : Option Reply) : Service := fun _ _ => ans

theorem called (lib : Service) (mem : Heap) (e : End) :
    HayateRustUllbcBlock.call lib mem e =
      HayateRustUllbcBlock.call (fixed (reply lib mem e)) mem e := by
  cases e with
  | call inv dst unwind =>
    simp only [HayateRustUllbcBlock.call,HayateRustUllbcCall.invoke,reply]
    cases prepare mem inv with
    | none => rfl
    | some pair =>
      rcases pair with ⟨req,after⟩
      simp only [Option.bind_eq_bind,Option.bind_some]
      have eq : HayateRustUllbcCall.respond lib after req =
          HayateRustUllbcCall.respond (fixed (lib after req)) after req := rfl
      rw [eq]
  | _ => rfl

def advance (lib : Service) (cleanup : Dispose) (i j : Nat) (mem : Heap) := do
  let raw ← source i j
  HayateRustUllbcBlock.run lib cleanup i raw mem

theorem freeze (lib : Service) (cleanup : Dispose) (i j : Nat) (mem : Heap) :
    advance lib cleanup i j mem =
      advance (fixed (query lib i j mem)) cleanup i j mem := by
  simp only [advance,query,HayateRustUllbcBlock.run]
  cases source i j with
  | none => rfl
  | some raw =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases raw.body.foldlM step mem with
    | none => rfl
    | some ready =>
      simp only [Option.bind_some]
      rw [called lib]
theorem unroll (lib : Service) (cleanup : Dispose) (i j fuel : Nat) (mem : Heap) :
    run lib cleanup i (fuel+1) (some j) mem =
      (advance lib cleanup i j mem).bind (fun out => run lib cleanup i fuel out.1 out.2) := by
  rw [run,advance]
  cases source i j with
  | none => rfl
  | some raw =>
    simp only [Option.bind_eq_bind,Option.bind_some]

theorem resume (hit : query lib i j mem = ans) :
    run lib cleanup i (fuel+1) (some j) mem =
      (advance (fixed ans) cleanup i j mem).bind
        (fun out => run lib cleanup i fuel out.1 out.2) := by
  rw [unroll,freeze,hit]

theorem silent (ok : query lib i j mem = none) :
    run lib cleanup i (0+1) (some j) mem = run (fixed none) cleanup i 1 (some j) mem := by
  rw [resume ok,unroll (fixed none)]
  congr 1
  funext pair
  cases pair.1 <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcResume
