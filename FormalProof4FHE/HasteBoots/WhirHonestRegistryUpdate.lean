module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRegistry

@[expose] public section
/-! Replace a single auxiliary digest while preserving parent-dependent
payloads at every other digest. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate
open NativeRootMessage (Digest)
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup)
open WhirStageReader (Spec Package Message resize)
open WhirRootRegistration (Registry packets root)
open scoped Classical
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (reg : Registry l z s t n m k) (pkg : Package l z s t n m k)

def select (r : Digest) : Bool → Package l z s t n m k
  | false => reg.template r
  | true => pkg

def left (p : Parent) : (flag : Bool) → Message (resize l (select reg pkg (root p) flag).leftWidth)
  | false => reg.left p
  | true => pkg.left.payload

def right (p : Parent) : (flag : Bool) → Message (resize z (select reg pkg (root p) flag).rightWidth)
  | false => reg.right p
  | true => pkg.right.payload

variable (key : Digest)

def update : Registry l z s t n m k where
  template r := select reg pkg r (decide (r = key))
  left p := left reg pkg p (decide (root p = key))
  right p := right reg pkg p (decide (root p = key))

theorem template (r : Digest) : (update reg pkg key).template r =
    if r = key then pkg else reg.template r := by
  by_cases eq : r = key <;> simp [update,eq,select]

def assemble (p : Parent) (flag : Bool) : Package l z s t n m k :=
  let x := select reg pkg (root p) flag
  {x with
    left := {x.left with payload := left reg pkg p flag}
    right := {x.right with payload := right reg pkg p flag}}

theorem packet (p : Parent) : packets (update reg pkg key) p =
    if root p = key then pkg else packets reg p := by
  change assemble reg pkg p (decide (root p = key)) = _
  by_cases h : root p = key
  · rw [ite_eq_left h,decide_eq_true h]
    rfl
  · rw [ite_eq_right h,decide_eq_false h]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate
