module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPublicCall
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLink

@[expose] public section
/-!
# Enter all public and verifier bodies from reference arguments alone
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRawImage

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S α : Type} {surface : Surface} {seed : Image} {x : Input}
    {a : Call α} {h : Handler S} {i fuel gas : Nat} {lib : Service}
    {next : Check} {demoCall : Bool} {s t : S} {dis : Dispose}
    {v : Datum} {mem out : Heap}
/-- Build a frame exclusively from raw arguments. -/
def loadFrame (arity : Nat) (seed : Image) : Heap
  | .localSlot 0 => .vacant
  | .localSlot (k+1) => if k < arity then seed.argument k else .vacant
  | .global g => seed.global g
  | .allocation j => seed.allocated j

/-- Public calls have no scalar arguments. The typed call parameter
    in the common frame entry function cannot affect these slots. -/
def dummy : Call Unit := ⟨fun _ => .fields [],.fields [],()⟩
theorem agree {fn : Body} (words : ∀ k, k < fn.arity → isWord fn k = true →
    seed.argument k = .bits (a.arg k).num) :
    loadFrame fn.arity seed = layout fn a seed := by
  funext r
  cases r with
  | localSlot d =>
    cases d with
    | zero => rfl
    | succ k =>
      simp only [loadFrame,layout]
      by_cases h : k < fn.arity
      · rw [ite_eq_left h,ite_eq_left h]
        cases e : isWord fn k with
        | true => exact words k h e
        | false => rfl
      · rw [ite_eq_right h,ite_eq_right h]
  | _ => rfl

theorem references {fn : Body} (empty : inputSlots fn = []) :
    loadFrame fn.arity seed = layout fn a seed := by
  apply agree
  intro k lt w
  have mem : k+1 ∈ inputSlots fn := List.mem_map.mpr
    ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr lt,w⟩,rfl⟩
  rw [empty] at mem
  contradiction

def verifier (surface : Surface) (x : Input) : Heap :=
  loadFrame 4 (actual x surface)

theorem verifier_start :
    enter surface.id a (actual x surface) = some (verifier surface x) := by
  rw [HayateRustUllbcArguments.startup]
  have empty : inputSlots (sourceBody surface.id) = [] := by cases surface <;> rfl
  rw [← references empty,verifier,(HayateRustUllbcPublic.arity surface).2.2]

theorem read : HayateRustUllbcArguments.readBack (verifier surface x) =
    some (x.verifierArgs surface) :=
  HayateRustUllbcArguments.reads (a := dummy) verifier_start
theorem linked (fmt : HayateRustUllbcPacking.Layout α) :
    verifier surface (HayateRustUllbcPacking.pack fmt a) =
      HayateRustUllbcLink.beginFrame fmt surface a := by
  have start := verifier_start (x := HayateRustUllbcPacking.pack fmt a)
    (a := HayateRustUllbcPacking.child a) (surface := surface)
  rw [HayateRustUllbcArguments.startup] at start
  exact Option.some.inj start.symm

theorem public_start :
    enter (HayateRustPrepared.entry surface demoCall) a (x.image surface) =
      some (loadFrame 3 (x.image surface)) := by
  rw [HayateRustUllbcPublic.initialized]
  have empty : inputSlots (sourceBody (HayateRustPrepared.entry surface demoCall)) = [] := by
    cases surface <;> cases demoCall <;> rfl
  have arity : (sourceBody (HayateRustPrepared.entry surface demoCall)).arity = 3 := by
    cases surface <;> cases demoCall <;> rfl
  rw [← references empty,arity]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRawImage
