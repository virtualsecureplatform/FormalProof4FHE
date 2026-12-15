module
public import FormalProof4FHE.HasteBoots.WhirPbsAssignment

@[expose] public section
/-! A gate has four base-field coordinates. Correct gate memories agree
on every coordinate whose gate definition and auxiliary input are fixed. -/
namespace FormalProof4FHE.HasteBoots.WhirGateFrame
open WhirGateLayout (Circuit)
open WhirGateCubic (Correct)
open WhirOtp (Memory pad eval)
open WhirGoldFour (basis)
open WhirAuxLinear (Equation)
open WhirStageWeights (Fits)
noncomputable section

variable {n m k : ℕ} {c d : Circuit n m k} {a g h : Memory}

theorem coordinate (old : Correct c a g) (new : Correct d a h)
    (i : ℕ) (bound : i < (m+1)*4)
    (same : ∀ j : Fin (m+1), j.val = i/4 → c.gates j = d.gates j) :
    g i = h i := by
  let j : Fin (m+1) := ⟨i/4,by omega⟩
  have first := old j
  rw [same j rfl] at first
  have eq : pad g (j.val*4) = pad h (j.val*4) := sub_left_inj.mp (first.symm.trans (new j))
  have atLane := congrFun (basis.equivFun.symm.injective eq) (⟨i%4,by omega⟩ : Fin 4)
  change g (i/4*4+i%4) = h (i/4*4+i%4) at atLane
  rwa [show i/4*4+i%4 = i by omega] at atLane

theorem unchanged (old : Correct c a g) (new : Correct d a h)
    (e : Equation) (bound : Fits ((m+1)*4) e.gate)
    (same : ∀ t ∈ e.gate, ∀ j : Fin (m+1), j.val = t.1/4 → c.gates j = d.gates j) :
    e.value a g = e.value a h := by
  have eq : eval g e.gate = eval h e.gate := by
    unfold eval
    apply congrArg List.sum
    apply List.map_congr_left
    intro t mem
    rw [coordinate old new t.1 (bound t mem) (same t mem)]
  rw [Equation.value,Equation.value,eq]

theorem unique (old : Correct c a g) (new : Correct c a h) (i : Fin n) :
    (c.equations i).value a g = (c.equations i).value a h :=
  unchanged old new _ (c.gate i) (fun _ _ _ _ => rfl)

end
end FormalProof4FHE.HasteBoots.WhirGateFrame
