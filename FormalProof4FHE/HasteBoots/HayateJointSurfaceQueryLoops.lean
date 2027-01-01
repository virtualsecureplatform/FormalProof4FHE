module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceQueryStack

@[expose] public section
/-! Prove stability of raw Rust calls, writes and loops when the byte prefix and both visit limits grow independently. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open Wire (Bytes)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Queries
variable {L i j visits fuel depth d n : ℕ} {S X Y : Type} {w : World}
    {x y z : S} {v : X} {b : Y} {lib : Imports S}
    {mem current after post : Heap} {req : Request} {ans : Reply} {pc : Option Nat}
    {raw : BasicBlock} {inv : Invocation} {exit : End} {xs : List Datum}
    {charge : S → ℕ} {track : S → List Bytes}
variable {api : Library L S} {h : Handler S} {callers : ℕ → ℕ → Service L S}

/-- The operational reply is stable as either execution limit grows.
The prefix length needed by a particular call may depend on its arguments. -/
def Serves (charge : S → ℕ) (w : World) (h : Handler S) (callers : ℕ → ℕ → Service L S)
    (fuel depth : ℕ) (track : S → List Bytes := fun _ => []) :=
  ∀ i j x mem req ans y, h i j x mem req = some (ans,y) → ∀ᶠ d in atTop,
    ∀ f t, fuel ≤ f → depth ≤ t → Reaches charge w d (callers f t i j x mem req) x ans y track

variable (service : Serves charge w h callers fuel depth track)
include service

theorem operation_ok (ok : call h i j x mem exit = some (after,y)) :
    ∀ᶠ d in atTop, ∀ f t, fuel ≤ f → depth ≤ t →
      Reaches charge w d (operation (callers f t) i j x mem exit) x after y track := by
  cases exit with
  | call inv dest unwind =>
    obtain ⟨req,cur,ans,updated,pass⟩ := invoked ok
    filter_upwards [service _ _ _ _ _ _ _ pass.called] with d served
    intro f t fv tv
    rw [operation,pass.prepared]
    exact (served f t fv tv).sequence (pure_return (placed pass))
  | _ =>
    cases ok
    exact Eventually.of_forall (fun _ _ _ _ _ => pure_return rfl)

theorem step_ok {cleanup : Dispose} (ok : block h cleanup i raw mem x = some (pc,after,y)) :
    ∀ᶠ d in atTop, ∀ f t, fuel ≤ f → depth ≤ t →
      Reaches charge w d (step (callers f t) cleanup i raw mem x) x (pc,after) y track := by
  obtain ⟨middle,curr,front,op,last⟩ := block_parts ok
  filter_upwards [operation_ok service op] with d issued
  intro f t fv tv
  rw [step,front]
  apply (issued f t fv tv).sequence
  apply pure_return
  rw [last]
  rfl

theorem loop_ok {cleanup : Dispose} (ok : run h cleanup i visits pc mem x = some (post,y)) :
    ∀ᶠ d in atTop, ∀ f t g, fuel ≤ f → depth ≤ t → visits ≤ g →
      Reaches charge w d (loop (callers f t) cleanup i g pc mem x) x post y track := by
  induction visits generalizing pc mem x with
  | zero =>
    cases pc with
    | some => contradiction
    | none =>
      cases ok
      exact Eventually.of_forall fun d f t g _ _ _ => by rw [loop];exact pure_return rfl
  | succ v ih =>
    cases pc with
    | none =>
      cases ok
      exact Eventually.of_forall fun d f t g _ _ _ => by rw [loop];exact pure_return rfl
    | some j =>
      obtain ⟨raw,next,mid,z,hit,first,rest⟩ := ran ok
      filter_upwards [step_ok service first,ih rest] with d hd tail
      intro f t g fv tv gv
      obtain _|g := g
      · omega
      rw [loop,hit]
      exact (hd f t fv tv).sequence (tail f t g fv tv (Nat.le_of_succ_le_succ gv))

end Queries

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
