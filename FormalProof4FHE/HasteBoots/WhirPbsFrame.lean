module
public import FormalProof4FHE.HasteBoots.WhirPbsAssignment

@[expose] public section
/-! The PBS compiler leaves all other rows and gate definitions intact,
including rows installed by the later verifier stages. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsFrame
open WhirPbsPlacement (assembled place pos write reserve)
open WhirPbsEmit (Block patch)
open WhirAuxBuilder (Linear CheckedGate patchedGate patchedRow)
open WhirStageAllocation (Mask Space rightSlot build)
open WhirTerminalMachine (Job)
open WhirTerminalCircuit (built)
open WhirGkrCircuit (full spec design)
open WhirLiftTerminal (fill)
open WhirLiftSource (Lift)
open WhirLookupRegistration (Setup)
noncomputable section

private theorem keep {I J T : Type} (f : I → J) (g : I → T) (x y : J → T)
    (j : J) (h : x j = y j) : Function.extend f g x j = Function.extend f g y j := by
  unfold Function.extend
  split <;> first | rfl | exact h

private theorem branch {T : Type} (p : Prop) [Decidable p] (x u v : T) (h : u = v) :
    (if p then x else u) = (if p then x else v) := by rw [h]

variable {br ks : Setup} {n m k : ℕ} (j : Job br ks n m k) (s : Space j)
    (a b : Mask) (left : Lift j.layout.plan.left j.layout.left.data)
    (right : Lift j.layout.plan.right j.layout.right.data)
    (block : Block m) (space : (rightSlot j s).val + 1 + block.rows.length ≤ n)

private theorem gate_aux {I J : Type} (p : WhirAuxBuilder.Patch I J n m)
    (x y : WhirMultiplicity.Lookup n m k) (i : Fin (m+1))
    (h : x.template.gates i = y.template.gates i) :
    (patchedGate p x i).row = (patchedGate p y i).row := by
  apply congrArg CheckedGate.row
  unfold patchedGate
  apply keep
  simp only [h]

theorem gate (i : Fin (m+1)) (fresh : ¬ ∃ p ∈ block.mul, p.idx = i) :
    (place j s a b left right block space).gates i =
      (assembled j s a b left right).gates i := by
  let old := built (fill (build j s a b left right)).layout
  let new := built (fill (build (write j s block space) (reserve j s block space) a b left right)).layout
  let p := patch block (pos j s block space)
  have free : ¬ ∃ t, (p.mul t).idx = i := by
    rintro ⟨t,eq⟩
    exact fresh ⟨_,List.get_mem block.mul t,eq⟩
  have e : new.template.gates i = old.template.gates i := by
    change (patchedGate p (WhirTopCircuit.base (design j.layout.plan)) i).row = j.layout.plan.template.gates i
    rw [patchedGate,Function.extend_apply' _ _ _ free]
    rfl
  have eq : full new = full old := by
    dsimp only [full, WhirGkrCircuit.inner, design, WhirTopCircuit.both]
    rfl
  change (patchedGate (full new) (WhirTopCircuit.base (design new)) i).row =
    (patchedGate (full old) (WhirTopCircuit.base (design old)) i).row
  rw [eq]
  exact gate_aux (full old) (WhirTopCircuit.base (design new)) (WhirTopCircuit.base (design old)) i e
set_option maxHeartbeats 600000 in
theorem row (i : Fin n) (fresh : ¬ ∃ t, pos j s block space t = i) :
    (place j s a b left right block space).equations i =
      (assembled j s a b left right).equations i := by
  let old := build j s a b left right
  let new := build (write j s block space) (reserve j s block space) a b left right
  let q := built (fill old).layout
  let p := built (fill new).layout
  have masks : WhirStageAllocation.row (write j s block space) (reserve j s block space) a b i =
      WhirStageAllocation.row j s a b i := by
    unfold WhirStageAllocation.row
    apply branch
    apply branch
    change patchedRow (patch block (pos j s block space))
      (WhirTopCircuit.base (design j.layout.plan)) i = _
    have fresh' : ¬ ∃ t, (patch block (pos j s block space)).pos t = i := fresh
    rw [patchedRow,Function.extend_apply' _ _ _ fresh']
    rfl
  have lift : WhirLiftTerminal.table new i = WhirLiftTerminal.table old i := by
    unfold WhirLiftTerminal.table
    apply keep
    exact masks
  have term : WhirTerminalCircuit.table (fill new).layout i =
      WhirTerminalCircuit.table (fill old).layout i := by
    unfold WhirTerminalCircuit.table
    apply keep
    exact lift
  have eq : full p = full q := by
    dsimp only [full, WhirGkrCircuit.inner, design, WhirTopCircuit.both]
    rfl
  have gkr : patchedRow (full p) (WhirTopCircuit.base (design p)) i =
      patchedRow (full q) (WhirTopCircuit.base (design q)) i := by
    rw [eq]
    unfold patchedRow
    apply keep
    exact term
  change WhirMultiplicity.equations (spec p) i = WhirMultiplicity.equations (spec q) i
  dsimp only [WhirMultiplicity.equations,spec,WhirAuxBuilder.install,WhirTopCircuit.base,design]
  apply branch
  apply branch
  exact congrArg Linear.row gkr

end
end FormalProof4FHE.HasteBoots.WhirPbsFrame
