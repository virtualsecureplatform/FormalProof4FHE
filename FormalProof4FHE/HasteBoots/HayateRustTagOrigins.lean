module
public import FormalProof4FHE.HasteBoots.HayateRustProjectTags

@[expose] public section
/-!
# Where a raw tag comes from after each projected Rust instruction
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTagOrigins

open HayateRustMir HayateRustRegisterView HayateRustProjectTags
open HayateRustCalls (Call Model)
open HayateRustCells HayateRustFrozen HayateRustSnapshots
open HayateRustSwitches
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

/-- A raw tag either comes from a known write (none) or still
    carries a particular register from the start of this frame. -/
abbrev Origin := Nat → Option Nat

variable {α : Type} {shape : Views} {o : Origin} {r : Register}
    {d src n : Nat} {bank : Bank α} {model : Model α} {a : Call α}
    {rhs : Rhs} {tag : Option Producer} {ref : SiteRef} {how : Poll} {job : Option SiteRef}
def read (shape : Views) (o : Origin) (d : Nat) : Option Nat :=
  if shape d = .separate then o d else none

def source (shape : Views) (o : Origin) : Rhs → Option Nat
  | .read i => read shape o i
  | _ => none

def write (o : Origin) (d : Nat) (v : Option Nat) : Origin :=
  fun i => if i = d then v else o i

def update (shape : Views) (o : Origin) : Instruction → Origin
  | .put d rhs => write o d (source shape o rhs)
  | .invoke _ d .. => write o d none
  | .unwrap _ | .visit _ => o

/-- Reinterpret the unobserved tags with a different entry register file.
    This changes neither a bank cell nor an explicitly produced tag. -/
def replace (init : Register) (o : Origin) (r : Register) : Register :=
  fun d => ((o d).map init).getD (r d)

theorem start (init r : Register) : replace init some r = init := by
  rfl

theorem twice (init other : Register) :
    replace init o (replace other o r) = replace init o r := by
  funext i
  unfold replace
  cases o i <;> rfl

theorem unchanged (init : Register) (safe : read shape o d = none) :
    registers shape bank (replace init o r) d = registers shape bank r d := by
  unfold registers
  cases e : shape d with
  | separate =>
    simp only [read,e,ite_true] at safe
    rw [replace,safe]
    rfl
  | disc | truth | presence => rfl

theorem independent (init : Register) :
    replace init (update shape o (.invoke ref d how job)) (HayateRustMir.set r d n) =
      HayateRustMir.set (replace init o r) d n := by
  funext i
  by_cases same : i = d <;> simp [replace,update,write,HayateRustMir.set,same]

theorem copied (init : Register) :
    ((source shape o rhs).map init).getD (integer model a bank
      (registers shape bank r) tag n rhs) =
    integer model a bank (registers shape bank (replace init o r)) tag n rhs := by
  cases rhs with
  | tag => rfl
  | any =>
    cases tag with
    | none => rfl
    | some k => cases k <;> rfl
  | read i =>
    simp only [source,read,integer,registers]
    cases shape i <;> rfl

theorem assigned (init : Register) :
    replace init (update shape o (.put d rhs)) (nextTag model a bank r shape d tag n rhs) =
      nextTag model a bank (replace init o r) shape d tag n rhs := by
  funext i
  by_cases same : i = d
  · subst i
    simp only [nextTag,HayateRustMir.set,update,write,replace,ite_true]
    exact copied init
  · simp only [nextTag,HayateRustMir.set,update,write,replace,ite_eq_right same]
end
end FormalProof4FHE.HasteBoots.HayateRustTagOrigins
