module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRawImage

@[expose] public section
/-!
# An ordinary raw public call followed by the actual selected verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSubmit

open HayateRustAccepted (Surface)
open HayateRustPrepared (prepared demo)
open HayateRustSource (sourceBody)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcFrame (enter Image)
open HayateRustUllbcDriver (Handler run)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcPassive (passive)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Service)
open HayateRustUllbcDispatch (Check Answer service cleanup unitResult verify forward)
open HayateRustUllbcMethod (cost)
open HayateRustUllbcPublic (Input)
open HayateRustCalls (Call)
open HayateRustUllbcFrame (isWord inputSlots layout)
open HayateRustUllbcArguments (actual)
open HayateRustUllbc (Body)
open HayateRustUllbcRawImage (dummy loadFrame verifier)
open HayateRustUllbcOrdinary (classify)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S α : Type} {surface : Surface} {seed : Image} {x : Input}
    {a : Call α} {h : Handler S} {i fuel gas : Nat} {lib : Service}
    {next : Check} {demoCall : Bool} {s t : S} {dis : Dispose}
    {v : Datum} {mem out : Heap}
/-- The selected release verifier receives only objects dereferenced
    by public code, with the original globals and backing storage.
    It executes the raw block interpreter with its own state. -/
def dispatch (h : Handler S) (dis : Dispose) (s : S) (surface : Surface) (x : Input)
    (fuel : Nat) : Check := fun decl values =>
  if decl = (sourceBody surface.id).decl then
    classify (do
      let seed ← HayateRustUllbcArguments.bind x.global x.extra values
      let (out,_) ← run h dis surface.id fuel (some 0) (loadFrame 4 seed) s
      (out (.localSlot 0)).present)
  else .failed
def submit (h : Handler S) (dis : Dispose) (s : S) (surface : Surface)
    (demoCall : Bool) (x : Input) (fuel gas inner : Nat) :=
  HayateRustUllbcPublicCall.runPublic (dispatch h dis s surface x inner)
    surface demoCall fuel gas dummy x

theorem verifier_return :
    verify (dispatch h dis s surface x fuel) surface x = .accepted ↔
      ∃ out t, run h dis surface.id fuel (some 0) (verifier surface x) s = some (out,t) ∧
        out (.localSlot 0) = unitResult := by
  simp only [verify,dispatch,ite_true,HayateRustUllbcArguments.receive,
    Option.bind_eq_bind,Option.bind_some,HayateRustUllbcOrdinary.accepted]
  change ((run h dis surface.id fuel (some 0) (verifier surface x) s).bind
    (fun p => (p.1 (.localSlot 0)).present)) = some unitResult ↔ _
  constructor
  · intro ok
    obtain ⟨⟨out,t⟩,ran,read⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨out,t,ran,?_⟩
    change (out (.localSlot 0)).present = some unitResult at read
    cases e : out (.localSlot 0) <;> rw [e] at read <;> cases read
    rfl
  · rintro ⟨out,t,ran,read⟩
    rw [ran,Option.bind_some]
    simp only [read]
    rfl
theorem accepted {inner : Nat} :
    submit h dis s surface demoCall x fuel gas inner = some unitResult ↔
      (demoCall = true → 2 ≤ fuel) ∧ cost surface ≤ gas ∧ x.valid surface = true ∧
      ∃ out t, run h dis surface.id inner (some 0) (verifier surface x) s = some (out,t) ∧
        out (.localSlot 0) = unitResult := by
  rw [submit,HayateRustUllbcPublicCall.accepted_iff,verifier_return]

theorem arbitrary {inner : Nat}
    (ok : submit h dis s surface demoCall x fuel gas inner = some unitResult) :
    ∃ t, ∀ {steps out u}, run h dis surface.id steps (some 0) (verifier surface x) s =
      some (out,u) → u = t ∧ out (.localSlot 0) = unitResult := by
  obtain ⟨_,_,_,out,t,ran,read⟩ := accepted.mp ok
  refine ⟨t,?_⟩
  intro steps out' u run'
  obtain ⟨rfl,rfl⟩ := HayateRustUllbcDriver.unique run' ran
  exact ⟨rfl,read⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSubmit
