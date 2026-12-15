module
public import FormalProof4FHE.HasteBoots.WhirHonestGateBounds

@[expose] public section
/-! Lift, terminal and stage mask rows read auxiliary memory only. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLinearRows
open WhirGoldFour (K)
open WhirAuxBuilder (Linear zeroTerms)
open WhirHonestGateBounds (Within plus times sum)
open WhirPulled (Source Query Lane projected pulled)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Column Data)
open WhirStageAllocation (Mask)
noncomputable section

variable {m n p h limit : ℕ} {s : Setup} (x : Source p) (q : Query p h)

theorem projection (i : Lane p) : Within limit (projected (m := m) x q i) := by
  unfold projected
  split
  · exact zeroTerms _
  · exact sum fun _ => times _ (zeroTerms _)

theorem source : Within limit (pulled (m := m) x q) := by
  unfold pulled
  split <;> exact sum fun _ => times _ (zeroTerms _)

theorem shared (b : WhirUsedSources.Bank p) (i : WhirUsedSources.Row b) :
    Within limit (WhirUsedSources.row (m := m) b q i) := by
  unfold WhirUsedSources.row
  split
  · exact projection _ _ _
  · exact plus (zeroTerms _) (times _ (zeroTerms _))

theorem column {D : Type} (y : K) (v : D → Linear m) (col : Column D)
    (ok : ∀ i, Within limit (v i)) : Within limit (WhirGkrTerminal.emit y v col) := by
  cases col with
  | tuple _ slot => exact sum fun i => times _ (ok (slot i))
  | affine _ _ terms => exact plus (zeroTerms _) (sum fun i => times _ (ok (terms i).2))

variable (c : Chain s n m) (d : Data s)

theorem fold (i : WhirTopFraction.Row s) (j : Fin 2) :
    Within limit (WhirGkrTerminal.fold c i j) :=
  plus (times _ (zeroTerms _)) (times _ (zeroTerms _))

theorem terminal (i : WhirGkrTerminal.Test d) :
    Within limit (WhirGkrTerminal.equation c d i) := by
  rcases i with i|⟨i,j⟩
  · exact shared _ _ _
  fin_cases j
  · exact plus (fold c i 0) (zeroTerms _)
  · exact plus (plus (fold c i 1) (zeroTerms _)) (times _ (column _ _ _ fun _ => source _ _))

theorem lift (z : WhirLiftSource.Lift c d) (i : WhirLiftSource.Target d) :
    Within limit (WhirLiftSource.equation c d z i) :=
  plus (zeroTerms _) (times _ (sum fun _ => sum fun _ => times _ (zeroTerms _)))

theorem mask (a : Mask) : Within limit (a.linear (m := m)) := by
  dsimp only [Within,Mask.linear]
  rw [WhirLedgerPads.decode]
  exact zeroTerms _

end
end FormalProof4FHE.HasteBoots.WhirHonestLinearRows
