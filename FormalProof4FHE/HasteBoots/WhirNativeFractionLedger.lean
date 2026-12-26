module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionFreeTables

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLedger

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval pad block scaled joined eval_block eval_scaled eval_joined)
open WhirGateLayout (Circuit)
open WhirStageWeights (eval_append)
open WhirGkrLayout (Chain Index eqValue)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec full allRows design)
open WhirMultiplicity (circuit)
open WhirAuxBuilder (Linear Patch)
open WhirNativeFractionFreeTables (Sparse)
open WhirTopFraction (Row)
open WhirLookupLayout (slots)
noncomputable section

variable {n m k : ℕ} {s br ks : Setup}

def form (c : Circuit n m k) (g : Memory) (z : K) :=
  ∑ i, z^(i.val+1) * eval g (c.equations i).gate

def piece {I J : Type} [Fintype J] (p : Patch I J n m) (g : Memory) (z : K) :=
  ∑ i, z^((p.pos i).val+1) * eval g (p.eqn i).row.gate

variable (d : Plan br ks n m k) (g : Memory) (z : K)

theorem outside (h : Sparse d) (i : Fin n) (empty : i ∉ Set.range (full d).pos) :
    ((circuit (spec d)).equations i).gate = [] := by
  change (WhirMultiplicity.equations (spec d) i).gate = []
  unfold WhirMultiplicity.equations
  split
  · rfl
  split
  · rfl
  · change (WhirAuxBuilder.patchedRow (full d) (WhirTopCircuit.base (design d)) i).row.gate = []
    rw [WhirAuxBuilder.patchedRow,Function.extend_apply' _ _ _ empty]
    exact h i

theorem trimmed (h : Sparse d) : form (circuit (spec d)) g z = piece (full d) g z := by
  symm
  refine Fintype.sum_of_injective _ (allRows d).rows _ _ ?_ ?_
  · intro i hi
    rw [outside d h i hi,show eval g [] = 0 from rfl,mul_zero]
  · intro j
    rw [spec,WhirAuxBuilder.installed_row _ _ (allRows d)]

theorem parts {I J L M : Type} [Fintype J] [Fintype M]
    (a : Patch I J n m) (b : Patch L M n m) :
    piece (WhirGkrCircuit.merge a b) g z = piece a g z + piece b g z :=
  Fintype.sum_sum_type _

def limb (i : ℕ) (w : K) := scaled w (block (i*4))

def topRow (i : ℕ) (a b c : K) : Terms :=
  limb (i+2) a ++ limb (i+3) b ++ limb (i+4) c ++ limb (i+0) (-c) ++ limb (i+1) (-c)

def layerRow (i : ℕ) (a b : K) : Terms :=
  limb (i+0) a ++ limb (i+1) a ++ limb (i+2) b

variable (c : Chain s n m)
def topPart := joined fun i : Row s =>
  let p := z^(c.stage.loc.eqBase + 3*i.val + 1)
  topRow (c.stage.loc.gateBase + 5*i.val) p (p*z) (p*z*z)

def layerPart := joined fun j : Index s =>
  let atRow := c.stage.loc.eqBase + 3*slots s.keys + 2*j.val + 1
  let w := z^(atRow+1) * eqValue c j
  joined fun i : Row s =>
    let a := w * (c.layers j).alpha^(2*i.val)
    layerRow (c.stage.loc.gateBase + 5*slots s.keys + 3*WhirGkrLayout.ordinal j i)
      a (a * (c.layers j).alpha)

theorem top :
    piece (WhirTopFraction.patch s c.stage.top c.stage.loc) g z = eval g (topPart z c) := by
  unfold piece topPart
  rw [Fintype.sum_prod_type,eval_joined]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [WhirTopFraction.patch,WhirTopFraction.position,WhirTopFraction.checks,
    Matrix.cons_val,
    WhirAuxBuilder.add,WhirAuxBuilder.output,WhirAuxBuilder.scale,WhirAuxBuilder.cell,
    WhirAuxBuilder.constant,WhirTopFraction.product,eval_append,eval_scaled,eval_block,
    show eval g [] = 0 from rfl,topRow,limb]
  norm_num
  ring

open WhirNativeFractionFreeRows (Independent addFree scaleFree totalFree constFree cellFree)
open WhirGkrLayer (startEq endEq children mask parent mix coeff weightP weightQ)

theorem maskIndependent (j : Index s) (w) : Independent (mask c j w) :=
  totalFree fun _ => scaleFree _ rfl

theorem parentIndependent (j : Index s) (i) : Independent (parent c j i) := by
  have hm (x y) : Independent (mix c j x y) :=
    addFree (scaleFree _ (cellFree _)) (scaleFree _ (cellFree _))
  exact addFree (scaleFree _ (hm _ _)) (scaleFree _ (hm _ _))

theorem startIndependent (j : Index s) : Independent (startEq c j) :=
  addFree (addFree (constFree _) (totalFree (parentIndependent c j))) (maskIndependent c j _)

theorem ends (j : Index s) :
    eval g (endEq c j).row.gate = ∑ i, eval g (children c j i).row.gate := by
  have e (w) : (mask c j w).row.gate = [] := maskIndependent c j w
  simp only [endEq,WhirAuxBuilder.add,WhirAuxBuilder.constant,WhirAuxBuilder.total,
    e,eval_append,eval_joined,show eval g [] = 0 from rfl,zero_add,add_zero]

theorem layers :
    piece (WhirGkrLayer.patch c) g z = eval g (layerPart z c) := by
  unfold piece layerPart
  rw [Fintype.sum_prod_type,eval_joined]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (startEq c j).row.gate = [] := startIndependent c j
  rw [Fin.sum_univ_two]
  simp only [WhirGkrLayer.patch,WhirGkrLayout.rowAt,WhirGkrLayout.position,Matrix.cons_val,
    h,show eval g [] = 0 from rfl,mul_zero,zero_add,ends,eval_joined]
  rw [Finset.mul_sum _ _ (z ^ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [children,weightP,weightQ,WhirAuxBuilder.add,WhirAuxBuilder.scale,
    WhirAuxBuilder.output,WhirGkrLayout.product,eval_append,eval_scaled,eval_block,layerRow,limb]
  norm_num
  ring

def branch := topPart z c ++ layerPart z c

def column :=
  (block (m*4) ++ branch z d.left) ++ branch z d.right

/-- Equality as a linear functional, including on cross openings at
other rows. Both the multiplicity equations and the unused positions
are accounted for before trimming the ledger. -/
theorem columnEq (h : Sparse d) :
    eval g (column d z) = pad g (m*4) + form (circuit (spec d)) g z := by
  rw [column,eval_append,eval_append,eval_block,trimmed _ _ _ h,full,parts]
  have both :
      piece (WhirTopCircuit.both (design d)) g z =
        eval g (topPart z d.left) + eval g (topPart z d.right) := by
    rw [← top,← top]
    exact parts g z _ _
  rw [both,WhirGkrCircuit.inner,parts,layers,layers,branch,branch,eval_append,eval_append]
  ac_rfl

open WhirGateBalance (balanced y)
open WhirAuxLinear (Ledger)

theorem firstClaim (h : Sparse d) (a : Memory) :
    let C := circuit (spec d)
    let w := balanced C a
    pad w 32276 + eval w (column d z) = y C a z := by
  intro C w
  rw [columnEq _ _ _ h,y,Ledger.gateValue,Ledger.gateTerms,eval_joined]
  simp only [eval_scaled]
  rw [← add_assoc]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLedger
