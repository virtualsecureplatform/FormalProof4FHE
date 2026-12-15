module
public import FormalProof4FHE.HasteBoots.WhirHonestLookup
public import FormalProof4FHE.HasteBoots.WhirHonestRegistered

@[expose] public section
/-! Read fraction validity from the compiled gate equations and derive
both forms of the lookup check from one masked histogram. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFractions
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirLiftSource (Tables)
open WhirTopFraction (cells registration)
open WhirHonestLookup (Member mult grouped)
open WhirGkrTree (Root Identity fraction)
open WhirGkrCircuit (Plan spec allRows)
open WhirHonestMultiplicity (Equations)
noncomputable section

variable {s br ks : Setup} {n m k : ℕ} (c : Chain s n m) (d : Data s) (t : Tables d)
    (a tail : Memory)

def Valid := ∀ i, WhirTopFraction.Valid (cells s c.stage.top i) a

theorem checks (ok : Valid c a) (root : Root c d t a) (h : Member d t) :
    Identity c d t a (mult d t a tail) ∧
    Equations (registration s c.stage.top c.stage.draws c.stage.delta) a (mult d t a tail) := by
  refine ⟨⟨fun i => (fraction c d t a root i (ok i)).1,
    fun g => grouped c d t a tail g h⟩,?_⟩
  intro g
  rw [grouped c d t a tail g h,
    WhirTopFraction.regroup a s c.stage.top c.stage.draws c.stage.delta ok g]
  unfold WhirTopFraction.combined
  apply Finset.sum_congr rfl
  intro i _
  rw [(fraction c d t a root i (ok i)).2]

theorem compiled (p : Plan br ks n m k) (g : Memory)
    (h : WhirRadixRows.Valid (WhirMultiplicity.circuit (spec p)) a g) :
    Valid p.left a ∧ Valid p.right a := by
  have rows := WhirAuxBuilder.holds a g _ _ (allRows p) h.2 h.1
  obtain ⟨tops,_⟩ := WhirGkrCircuit.split _ _ rows
  exact ⟨WhirTopFraction.sound a g br p.left.stage.top p.left.stage.loc
    ⟨fun i => tops.1 (.inl i),fun j => tops.2 (.inl j)⟩,
    WhirTopFraction.sound a g ks p.right.stage.top p.right.stage.loc
    ⟨fun i => tops.1 (.inr i),fun j => tops.2 (.inr j)⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFractions
