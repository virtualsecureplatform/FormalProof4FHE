module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReceipt

@[expose] public section
/-!
# Recover each successful block from the raw handler and its output
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReplay

open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Service Request Reply prepare respond compute)
open HayateRustUllbcStore (write)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcExit (Dispose leave checked success)
open HayateRustUllbcConditions (source)
open HayateRustUllbcDriver
open HayateRustUllbcReceipt (atState Account called)
open HayateRustUllbcCapture (Segment capture)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem out : Heap} {s t : S} {lib : Service} {cleanup : Dispose}
    {i j k fuel gas : Nat} {pc : Option Nat} {inv : Invocation} {bb : BasicBlock}
    {req : Request} {reply : Reply}
    {h : Handler S} {ev : Option Receipt} {term : End} {res : Next S}
/-- A completed frame with a checked result must finish at an Ok.
    A block with a successor has no return condition. -/
def Good (i : Nat) (pc : Option Nat) (mem : Heap) : Prop :=
  pc = none → checked i = true → success (mem (.localSlot 0)) = true

theorem inherited (ok : run h cleanup i fuel pc mem s = some (out,t))
    (good : Good i none out) : Good i pc mem := by
  rintro rfl
  rw [run] at ok
  cases ok
  exact good rfl
theorem leave_checked (ok : leave cleanup false mem term = some (pc,out))
    (good : Good i pc out) : leave cleanup (checked i) mem term = some (pc,out) := by
  cases term with
  | ret =>
    rw [leave] at ok
    obtain ⟨v,success₀,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [leave,HayateRustUllbcExit.result]
    rw [HayateRustUllbcExit.result] at success₀
    obtain ⟨x,loaded,eq⟩ := Option.bind_eq_some_iff.mp success₀
    cases h : checked i with
    | false => rw [loaded]; rfl
    | true =>
      have accepted := good rfl h
      cases v₀ : mem (.localSlot 0) <;> rw [v₀] at loaded accepted <;>
        cases loaded <;>
        simp only [Datum.present,Option.bind_eq_bind,Option.bind_some,accepted,
          Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte,pure]
  | _ => exact ok
theorem completed (ok : block h cleanup i bb mem s = some res) :
    ∃ current after,
      bb.body.foldlM HayateRustUllbcRvalue.step mem = some current ∧
      call h i bb.number s current bb.exit = some (after,res.state,res.receipt) ∧
      leave cleanup false after bb.exit = some (res.pc,res.heap) := by
  rw [block] at ok
  obtain ⟨current,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨after,u,event⟩,invoke,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,exit,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨_,_,body,invoke,exit⟩

theorem charged (ok : block h cleanup i bb mem s = some res) :
    Account h i bb.number s res.state res.receipt := by
  obtain ⟨_,_,_,invoke,_⟩ := completed ok
  exact (called invoke).1

theorem replay (ok : block h cleanup i bb mem s = some res)
    (good : Good i res.pc res.heap) (hit : Matches lib res.receipt) :
    HayateRustUllbcBlock.run lib cleanup i bb mem = some (res.pc,res.heap) := by
  obtain ⟨_,_,body,invoke,exit⟩ := completed ok
  simp only [HayateRustUllbcBlock.run,body,(called invoke).2 lib hit,
    Option.bind_eq_bind,Option.bind_some]
  exact leave_checked exit good
theorem captured (ok : block h cleanup i bb mem s = some res)
    (good : Good i res.pc res.heap) (hit : Matches lib res.receipt) :
    ∃ seg, capture lib cleanup i bb mem = some seg ∧
      seg.next = res.pc ∧ seg.out = res.heap := by
  have run := replay ok good hit
  rw [← HayateRustUllbcCapture.erase] at run
  obtain ⟨seg,c,eq⟩ := Option.map_eq_some_iff.mp run
  exact ⟨seg,c,Prod.mk.inj eq⟩

theorem recorded (ok : block h cleanup i bb mem s = some res)
    (good : Good i res.pc res.heap) :
    ∃ seg, capture (atState h i bb.number s) cleanup i bb mem = some seg ∧
      seg.next = res.pc ∧ seg.out = res.heap :=
  captured ok good (charged ok).matches
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReplay
