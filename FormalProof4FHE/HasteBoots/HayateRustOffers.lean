module
public import FormalProof4FHE.HasteBoots.HayateRustEntrypoint

@[expose] public section
/-!
# Reconstruct the operands of an observed invocation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOffers

open HayateRustMarshal HayateRustCells HayateRustCalls
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {pow : Powers α} {a c : Call α}
open HayateRustInstructions (OperandRule general)
variable {g : OperandRule α}

/-- The relational semantics observes the Goldilocks residue for this
one operation. A caller may supply either lazy representation. -/
def residue : Powers α := fun p i v => if Generator p i v then some v else none

def Complete (g : OperandRule α) (fn : Powers α) :=
  ∀ {p i v}, g.generate p i v → fn p i v = some v

theorem lawful : Faithful (residue (α := α)) := by
  intro p i v f eq
  unfold residue at eq
  split at eq
  · cases eq; assumption
  · cases eq

theorem total : Complete general (residue (α := α)) := by
  intro p i v eq
  exact ite_eq_left eq

variable {i : Nat} {cell : Cell α} {cs : List (Cell α)}

theorem same (h : g.accepts a c i cell) (ok : Complete g pow) :
    load pow a (c.arg i) cell = some (c.arg i) := by
  cases cell <;> simp only [OperandRule.accepts,Cell.supplied,load] at h ⊢
  · exact congrArg some h.symm
  · exact congrArg some h.symm
  · exact congrArg some h.symm
  · exact congrArg some h.symm
  · exact ok h
  · exact ite_eq_left h
  · exact ite_eq_left h
  · exact ite_eq_left h

theorem unchanged : store c i (c.arg i) = c := by
  unfold store
  have eq : (fun j => if j = i then c.arg i else c.arg j) = c.arg := by
    funext j
    split <;> simp_all
  rw [eq]

theorem restore (h : g.reads a c i cs) (ok : Complete g pow) :
    fill pow a cs i c = some c := by
  induction cs generalizing i with
  | nil => rfl
  | cons d ds ih =>
    rw [fill,same h.1 ok]
    change fill pow a ds (i+1) (store c i (c.arg i)) = some c
    rw [unchanged]
    exact ih h.2
end
end FormalProof4FHE.HasteBoots.HayateRustOffers
