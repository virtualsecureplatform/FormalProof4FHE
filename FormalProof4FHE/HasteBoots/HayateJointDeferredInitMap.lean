module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredMode
public import FormalProof4FHE.HasteBoots.HayateJointNormal

@[expose] public section
/-! Projection of physical row counts and tree IDs using the two extracted closures. The index test checks the complete stage slice. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Deferred

namespace Init

def project (body : Body) (x : Cell X) : Cell X :=
  let vm : Machine X Unit := ⟨fun _ => .empty,fun _ _ _ => none⟩
  let m : Locals X Unit := ⟨fun i => if i = 2 then ok x else .empty,()⟩
  match vm.run body (.atBlock 0 m) 1 with
  | .returned y _ => y
  | _ => .empty

theorem physical_project (n : Nat) (rowMap : Cell X) :
    project physicalCount (.pair (.word n) rowMap) = .word n := rfl

theorem root_project (root : Cell X) :
    project rootAt (ok root) = root := rfl

def array (f : Cell X → Cell X) (x : Cell X) := ofList id (Source.collect f x)

def columns (k : Nat) (x : Cell X) := array (fun y => y.field k) x

theorem array_ofList {A : Type} (f : Cell X → Cell X) (put : A → Cell X) (xs : List A) :
    array f (ofList put xs).cell = ofList (f ∘ put) xs := by
  rw [array,Source.collect_ofList,ofList_map]
  rfl

def indexes (x : Cell X) : List Nat :=
  Source.collect (fun v => match v with
    | .word i => i
    | _ => 2^64) x

def positions (x : Cell X) (n : Nat) : Prop :=
  let ids := indexes x
  0 < ids.length ∧ ids.length ≤ n ∧ ids.Nodup ∧ ∀ i ∈ ids, i < n

def mask (x : Cell X) (n : Nat) : Cell X :=
  if positions x n then .present .empty else .absent

theorem mask_some {x : Cell X} {n : Nat} (h : positions x n) :
    mask x n = .present .empty := ite_eq_left h

end Init

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
