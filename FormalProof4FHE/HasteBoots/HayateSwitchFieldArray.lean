module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeFieldCast
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun

@[expose] public section
/-! Representation-only operations use the raw array supplied by
the surrounding frame. The callback in from_base_fn can modify its
state and can run out of input. The wrapper preserves both outcomes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace FieldArray
variable {H : Type}

def wrap (v : Cell X) := Cell.data 0 fun i => if i = 0 then v else .empty

def view (v : Cell X) :=
  Code.evaluate (Code.plain fun _ _ => none) Code.fieldView 1 [wrap v]

theorem view_vector (f : Nat → Cell X) :
    view (.vector 6 f) = some (.vector 6 f) := by rfl

theorem view_custom (x : X) : view (.custom x) = some (.custom x) := by rfl

abbrev Build (X H : Type) := Cell X → H → Option (Cell X × H)

def vm (build : Build X H) : Machine X H :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 423,[cap] => (build cap m.state).map fun (v,s) => (v,{m with state := s})
    | _,_ => none⟩

def generate (build : Build X H) (cap : Cell X) (s : H) :=
  (Code.eval (vm build) Code.fieldGenerate 2 [cap] s).map fun (v,h) => (v.field 0,h)

theorem generate_eq (build : Build X H) : generate build = build := by
  funext cap s
  let m := Code.before (vm build) Code.fieldGenerate 0 [cap] s
  have h : Code.invoke (vm build) Code.fieldGenerate 1 [cap] s = Code.resume 2 2
      ((build cap s).map fun (v,h) => (v,{m with state := h})) := by rfl
  rw [generate,Code.eval,Code.invoke_add _ _ 1 1,h]
  cases build cap s with
  | none => rfl
  | some pair => rcases pair with ⟨_,_⟩; rfl

end FieldArray
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
