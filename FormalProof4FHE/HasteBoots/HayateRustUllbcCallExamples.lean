module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCapture

@[expose] public section
/-!
# Kernel examples for heap effects, indirect calls, exits and captured writes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallExamples

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service invoke)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcExit (Dispose leave result)
open HayateRustUllbcCapture (capture)
open HayateRustUllbcBlock (run)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


private def sample : Heap
  | .localSlot 1 => .pointer (.root (.allocation 5)) none
  | .localSlot 2 => .bits 1
  | .localSlot 3 => .bits 0
  | .localSlot 4 => .bits 27
  | .localSlot 5 => .function 82
  | .localSlot 7 => .pointer (.root (.global 1)) none
  | .allocation 5 => .bits 95
  | .global 1 => .bits 31
  | _ => .vacant

private def execute (changes : List HayateRustUllbcEffects.Change) :=
  effects sample [sample (.localSlot 1),sample (.localSlot 7)] changes

private def bits (mem : Heap) (r : Root) := (mem r).bits?

example : (execute [.update (.arg 0) (.bits 11)]).bind
    (bits · (.allocation 5)) = some 11 := by decide +kernel
example : (execute [.update (.arg 0) (.bits 11)]).bind
    (bits · (.localSlot 4)) = some 27 := by decide +kernel
example : (execute [.allocate 6 (.bits 32)]).bind
    (bits · (.allocation 6)) = some 32 := by decide +kernel
example : (execute [.allocate 5 (.bits 42)]).isNone = true := by decide +kernel
example : (execute [.allocate 6 (.bits 7),.allocate 6 (.bits 9)]).isNone = true := by decide +kernel
example : (execute [.update (.arg 1) (.bits 0)]).isNone = true := by decide +kernel
example : (execute [.update (.arg 2) (.bits 0)]).isNone = true := by decide +kernel
-- A freshly installed pointer cannot give the service a new write target.
example : (execute [
    .update (.arg 0) (.pointer (.root (.localSlot 4)) none),
    .update (.deref (.arg 0)) (.bits 0)]).isNone = true := by decide +kernel
private def indirect (xs : List Operand) : Invocation :=
  ⟨.slot 0 0,.indirect (.move (.slot 5 0)),xs⟩

private def reply : Service := fun _ req =>
  match req.func,req.values with
  | .indirect 82,[.bits 27] => some ⟨.bits 9,[]⟩
  | _,_ => none

private def moved : Operand := .move (.slot 4 0)
private def copied : Operand := .copy (.slot 4 0)
private def unrestricted : Service := fun _ _ => some ⟨.bits 1,[]⟩
private def tested := invoke reply sample (indirect [moved])

example : tested.bind (bits ·.2 (.localSlot 0)) = some 9 := by decide +kernel
example : tested.bind (bits ·.2 (.localSlot 4)) = none := by decide +kernel
example : (tested.bind fun pair => (pair.2 (.localSlot 5)).present).isNone = true := by decide +kernel
example : (invoke unrestricted sample (indirect [moved,copied])).isNone = true := by decide +kernel
example : (invoke unrestricted sample (indirect [.copy (.slot 5 0)])).isNone = true := by decide +kernel

example : (invoke unrestricted sample (indirect [copied,moved])).isSome = true := by decide +kernel

private def dispose : Dispose := fun _ _ _ => some []
private def route (e : End) := leave dispose false sample e
private def positive := Operand.move (.slot 2 0)
private def zero := Operand.move (.slot 3 0)
private def reason := Panic.bounds copied zero

example : (route (.check positive true reason 7 8)).bind Prod.fst = some 7 := by decide +kernel
example : (route (.check zero true reason 7 8)).isNone = true := by decide +kernel
example : (route (.bool moved 7 8)).isNone = true := by decide +kernel
example : (route (.bool zero 7 8)).bind Prod.fst = some 8 := by decide +kernel
example : (route (.switchInt moved [(27,1),(27,2)] 4)).bind Prod.fst = some 1 := by decide +kernel
example : (route (.switchInt moved [(27,1)] 4)).bind (bits ·.2 (.localSlot 4)) =
    none := by decide +kernel
example : (route (.drop (.slot 4 0) 0 1 2)).bind Prod.fst = some 1 := by decide +kernel
example : (route (.drop (.slot 4 0) 0 1 2)).bind (bits ·.2 (.localSlot 4)) =
    none := by decide +kernel
example : (route (.abort false)).isNone = true := by decide +kernel
private def checked (v : Datum) :=
  result true (HayateRustUllbcStore.replace sample (.localSlot 0) v)

example : (checked (.data 10 (some 0) [.tuple []])).isSome = true := by decide +kernel
example : (checked (.data 10 (some 1) [.tuple []])).isNone = true := by decide +kernel
example : (checked (.data 10 (some 0) [.vacant])).isNone = true := by decide +kernel
example : (checked (.data 10 (some 0) [])).isNone = true := by decide +kernel
example : (checked (.data 13 (some 0) [.tuple []])).isNone = true := by decide +kernel

private def block : BasicBlock :=
  ⟨0,[.live 0,.dead 2],.call (indirect [moved]) 2 1⟩

private def captured := capture reply dispose HayateRustSource.serveDirect.id block sample

example : (run reply dispose HayateRustSource.serveDirect.id block sample).bind Prod.fst = some 2 := by decide +kernel
example : captured.bind (·.next) = some 2 := by decide +kernel
example : captured.bind (bits ·.out (.localSlot 0)) = some 9 := by decide +kernel
example : captured.bind (bits ·.out (.localSlot 2)) = none := by decide +kernel
example : (captured.bind fun s => s.writes.getLast?).bind (bits ·.before (.localSlot 4)) =
    some 27 := by decide +kernel
example : (captured.bind fun s => s.writes.getLast?).bind (bits ·.after (.localSlot 4)) =
    none := by decide +kernel
example : (capture (fun _ _ => none) dispose HayateRustSource.serveDirect.id block sample).isNone = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallExamples
