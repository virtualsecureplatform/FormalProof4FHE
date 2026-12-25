module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionFreeRows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionFreeTables

open WhirAuxBuilder (Linear)
open WhirNativeFractionFreeRows
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data Test Column)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan)
open WhirTerminalMachine (Job)
open WhirStageAllocation (Mask Space)
open WhirPulled (Source Lane Query)
open WhirPbsPlacement (write)
open scoped Classical
noncomputable section

variable {m n k p h : ℕ} {s br ks : Setup}

theorem projectedFree (x : Source p) (q : Query p h) (j : Lane p) :
    Independent (WhirPulled.projected (m := m) x q j) := by
  unfold WhirPulled.projected
  split
  · rfl
  · exact totalFree fun _ => scaleFree _ rfl

theorem pulledFree (x : Source p) (q : Query p h) :
    Independent (WhirPulled.pulled (m := m) x q) := by
  unfold WhirPulled.pulled
  split <;> exact totalFree fun _ => scaleFree _ rfl

theorem usedFree (b : WhirUsedSources.Bank p) (q : Query p h) (r : WhirUsedSources.Row b) :
    Independent (WhirUsedSources.row (m := m) b q r) := by
  unfold WhirUsedSources.row
  split
  · exact projectedFree _ _ _
  · exact addFree rfl (scaleFree _ rfl)

theorem emittedFree {D : Type} (y) {f : D → Linear m} (a : ∀ i, Independent (f i))
    (col : Column D) : Independent (WhirGkrTerminal.emit y f col) := by
  cases col with
  | tuple _ _ => exact totalFree fun _ => scaleFree _ (a _)
  | affine _ _ _ =>
    exact addFree (constFree _) (totalFree fun _ => scaleFree _ (a _))

theorem terminalFree (c : Chain s n m) (d : Data s) (t : Test d) :
    Independent (WhirGkrTerminal.equation c d t) := by
  have row (i) (v) : Independent (WhirGkrTerminal.fold (m := m) c i v) :=
    addFree (scaleFree _ (cellFree _)) (scaleFree _ (cellFree _))
  rcases t with t|⟨i,v⟩
  · exact usedFree _ _ _
  fin_cases v
  · exact addFree (row i 0) (constFree _)
  · exact addFree (addFree (row i 1) (constFree _))
      (scaleFree _ (emittedFree _ (fun _ => pulledFree _ _) _))

theorem liftFree (c : Chain s n m) (d : Data s) (z : WhirLiftSource.Lift c d)
    (t : WhirLiftSource.Target d) : Independent (WhirLiftSource.equation c d z t) :=
  addFree rfl (scaleFree _ (totalFree fun _ => totalFree fun _ => scaleFree _ rfl))

theorem maskFree (x : Mask) : Independent (x.linear (m := m)) := by
  simp only [Independent,Mask.linear,WhirLedgerPads.decode,WhirAuxLinear.otp]

theorem extendFree {I J : Type} (f : I → J) {a : I → Linear m} {b : J → Linear m}
    (h₁ : ∀ i, Independent (a i)) (h₂ : ∀ j, Independent (b j)) (j) :
    Independent (Function.extend f a b j) := by
  rw [Function.extend_def]
  split
  · exact h₁ _
  · exact h₂ _

def Sparse (d : Plan br ks n m k) := ∀ i, (d.template.equations i).gate = []

theorem terminalRows (u : WhirTerminalCircuit.Layout br ks n m k) (h : Sparse u.plan) :
    Sparse (WhirTerminalCircuit.built u) := by
  intro i
  change Independent (WhirTerminalCircuit.table u i)
  unfold WhirTerminalCircuit.table
  refine extendFree _ ?_ ?_ i
  · rintro (t|t) <;> exact terminalFree _ _ _
  · exact fun u => h u

theorem liftRows (u : WhirLiftTerminal.Stage br ks n m k)
    (h : Sparse u.job.layout.plan) :
    Sparse (WhirLiftTerminal.fill u).layout.plan := by
  intro i
  change Independent (WhirLiftTerminal.table u i)
  unfold WhirLiftTerminal.table
  refine extendFree _ ?_ ?_ i
  · rintro (t|t) <;> exact liftFree _ _ _ _
  · exact fun u => h u

variable (j : Job br ks n m k) (e : Space j)

theorem stageRows (a b : Mask) (h : Sparse j.layout.plan) :
    Sparse (WhirStageAllocation.patch j e a b).layout.plan := by
  intro i
  change Independent (WhirStageAllocation.row j e a b i)
  unfold WhirStageAllocation.row
  split
  · exact maskFree _
  split
  · exact maskFree _
  · exact h i

theorem writtenRows (block : WhirPbsEmit.Block m)
    (room : (WhirStageAllocation.rightSlot j e).val + 1 + block.rows.length ≤ n)
    (h : Sparse j.layout.plan) (ok : EmptyRows block) (none : block.mul.length = 0) :
    Sparse (write j e block room).layout.plan := by
  let patch := WhirPbsEmit.patch block (WhirPbsPlacement.pos j e block room)
  intro i
  change Independent (WhirAuxBuilder.patchedRow patch
    (WhirTopCircuit.base (WhirGkrCircuit.design j.layout.plan)) i)
  unfold WhirAuxBuilder.patchedRow
  refine extendFree _ ?_ ?_ i
  · exact fun u => ok none _ (List.get_mem _ u)
  · exact fun u => h u

variable {pl pr rl rr : ℕ} {l : WhirStageReader.Spec pl rl} {r : WhirStageReader.Spec pr rr}

theorem packageRows (v : WhirStageReader.Package l r br ks n m k)
    (h : Sparse v.job.layout.plan) :
    Sparse (WhirTerminalCircuit.built (WhirLiftTerminal.fill (WhirStageReader.make v)).layout) :=
  terminalRows _ (liftRows _ (stageRows _ _ _ _ h))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionFreeTables
