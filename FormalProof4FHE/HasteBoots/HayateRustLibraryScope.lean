module
public import FormalProof4FHE.HasteBoots.HayateRustPrivacy

@[expose] public section
/-!
# The verifier library cannot call a public wrapper
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLibraryScope

open HayateRustMir HayateRustSource
open HayateRustPrivacy (places slots)
open HayateRustReturnValues (target)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j : Nat} {bb : Block} {ref : SiteRef}
/-- The public entry points follow the verifier library in the release
    method table. Check all calls, workers and conditional markers. -/
abbrev boundary := callReadyDirect.id

def permitted (i : Nat) (ref : SiteRef) : Bool :=
  match target i ref with
  | .body j => decide (j < boundary)
  | .foreign _ => true

def closedAt (i : Nat) :=
  (methods i).blocks.all fun bb => (places bb).all (permitted i)

set_option maxHeartbeats 54000000 in
set_option maxRecDepth 58000 in
theorem closed : (List.range boundary).all closedAt = true := by decide +kernel
def Safe (i : Nat) (ref : SiteRef) : Prop :=
  ∀ ⦃j⦄, target i ref = .body j → j < boundary

def Allowed (i : Nat) (op : Instruction) : Prop :=
  ∀ ref ∈ slots op, Safe i ref

def Trailer (i : Nat) : Terminator → Prop
  | .bool _ _ _ (some ref) => Safe i ref
  | _ => True

theorem safe (inside : i < boundary) (hit : bb ∈ (methods i).blocks)
    (used : ref ∈ places bb) : Safe i ref := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp closed i (List.mem_range.mpr inside)) bb hit) ref used
  intro j fn
  unfold permitted at h
  rw [fn,decide_eq_true_eq] at h
  exact h

theorem body (inside : i < boundary) (hit : bb ∈ (methods i).blocks) :
    ∀ op ∈ bb.instructions, Allowed i op :=
  fun op here _ used =>
    safe inside hit (List.mem_append_left _ (List.mem_flatMap.mpr ⟨op,here,used⟩))

theorem exit (inside : i < boundary) (hit : bb ∈ (methods i).blocks) :
    Trailer i bb.endOp := by
  cases h : bb.endOp <;> try exact trivial
  rename_i d yes no mark
  cases mark with
  | none => exact trivial
  | some ref =>
    apply safe inside hit (ref := ref)
    simp only [places,h,List.mem_append,List.mem_singleton,or_true]
end
end FormalProof4FHE.HasteBoots.HayateRustLibraryScope
