module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceObservedPQ

@[expose] public section
/-! Preserve every return and every failure when auxiliary state is erased from release calls, branch evaluation and loops. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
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
namespace Erasure

variable {S T X : Type} {f : T → S} {h : Handler S} {g : Handler T}
    {lib : Imports S} {aux : Imports T} {depth fuel i j : ℕ} {x : T} {y : S}
    {mem : Heap} {xs : List Datum} {ans : Reply} {exit : End} {inv : Invocation}
    {req : Request} {pc : Option Nat} {raw : BasicBlock} {dispose : Dispose}

def dropState (f : T → S) (pair : X × T) : X × S := (pair.1,f pair.2)

def forget (f : T → S) (v : Option (X × T)) := v.map (dropState f)

def eraseBlock (f : T → S) (v : Option (Option Nat × Heap × T)) :=
  v.map (fun r => (r.1,r.2.1,f r.2.2))

def Compatible (f : T → S) (g : Handler T) (h : Handler S) :=
  ∀ i j x mem req, forget f (g i j x mem req) = h i j (f x) mem req

structure Silent (f : T → S) (aux : Imports T) (lib : Imports S) : Prop where
  payload : aux.payload = lib.payload
  cleanup : aux.cleanup = lib.cleanup
  foreign : Compatible f aux.foreign lib.foreign

namespace Compatible
variable (ok : Compatible f g h)
include ok

theorem invocation (i j : ℕ) (x : T) (mem : Heap) (inv : Invocation) :
    forget f (invoke g i j x mem inv) = invoke h i j (f x) mem inv := by
  unfold invoke
  cases hit : prepare mem inv with
  | none => rfl
  | some input =>
    obtain ⟨req,mid⟩ := input
    simp only [Option.bind_eq_bind,Option.bind_some,←ok i j x mid req]
    cases turn : g i j x mid req with
    | none => rfl
    | some result =>
      obtain ⟨ans,z⟩ := result
      simp only [forget,Option.map_some,dropState,Option.bind_some]
      cases ans.value.present with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases effects mid req.values ans.changes with
        | none => rfl
        | some curr =>
          simp only [Option.bind_some]
          cases write curr inv.dest v <;> rfl

theorem operation (i j : ℕ) (x : T) (mem : Heap) (exit : End) :
    forget f (call g i j x mem exit) = call h i j (f x) mem exit := by
  cases exit with
  | call => exact ok.invocation ..
  | _ => rfl

theorem step (i : ℕ) (x : T) (mem : Heap) (raw : BasicBlock) :
    eraseBlock f (block g dispose i raw mem x) = block h dispose i raw mem (f x) := by
  unfold block
  cases localSteps raw.body mem with
  | none => rfl
  | some mid =>
    simp only [Option.bind_eq_bind,Option.bind_some,←ok.operation i raw.number x mid raw.exit]
    cases call g i raw.number x mid raw.exit with
    | none => rfl
    | some result =>
      obtain ⟨next,z⟩ := result
      simp only [forget,Option.map_some,dropState,Option.bind_some]
      cases leave dispose false next raw.exit with
      | none => rfl
      | some endp => cases endp; rfl

theorem loop (i fuel : ℕ) (pc : Option Nat) (mem : Heap) (x : T) :
    forget f (run g dispose i fuel pc mem x) = run h dispose i fuel pc mem (f x) := by
  induction fuel generalizing pc mem x with
  | zero => cases pc <;> rfl
  | succ fuel ih =>
    cases pc with
    | none => rfl
    | some j =>
      rw [run,run]
      cases source i j with
      | none => rfl
      | some raw =>
        simp only [Option.bind_eq_bind,Option.bind_some,←ok.step (dispose := dispose) i x mem raw]
        cases block g dispose i raw mem x with
        | none => rfl
        | some out =>
          obtain ⟨next,post,z⟩ := out
          exact ih next post z

end Compatible

end Erasure

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
