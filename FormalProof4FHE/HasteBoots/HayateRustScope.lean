module
public import FormalProof4FHE.HasteBoots.HayateRustRun
public import FormalProof4FHE.HasteBoots.HayateRustFold

@[expose] public section
/-!
# Call sites of the two scalar challenge loops

On these subgraphs every external operation is a message, a sextic
challenge or a return. No other hash or reader may intervene.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustScope

open HayateRustCalls HayateRustSource HayateRustRun HayateRustOpening HayateRustFold

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000

abbrev post := "helper::transcript::impl::append_message"
abbrev step := "pcs::matrix_weighted::whir::batchfold::challenge"

def inside (name : String) : Bool :=
  [rounds,point,step,post,challenge,"mir::return",""].contains name

private theorem selected (i : Nat) (yes : inside (library i).name = true) :
    i = variablePoint.id ∨ i = variableStep.id ∨ i = quadraticSteps.id := by
  have check : ∀ i : Fin HayateRustSource.count, inside (library i.val).name = true →
      i.val = variablePoint.id ∨ i.val = variableStep.id ∨ i.val = quadraticSteps.id := by decide +kernel
  by_cases lt : i < HayateRustSource.count
  · exact check ⟨i,lt⟩ yes
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
  rw [h,Nat.add_comm] at yes
  change inside v16.method.name = true at yes
  exact False.elim ((by decide +kernel : inside v16.method.name ≠ true) yes)

theorem closed : Closed library inside := by
  intro i yes l
  rcases selected i yes with rfl|rfl|rfl <;>
    match l with
    | 0 | 1 | 2 | 3 | _+4 => rfl

end FormalProof4FHE.HasteBoots.HayateRustScope
