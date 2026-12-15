module
public import FormalProof4FHE.HasteBoots.WhirPbsTransfer

@[expose] public section
/-! Bound every gate read in the two GKR patches by the end of
the last layer, independently of the values in the transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateBounds
open WhirGoldFour (K)
open WhirAuxBuilder (Linear MulRow add output cell constant scale total zeroTerms)
open WhirStageWeights (Fits fits_block fits_append fits_joined fits_scaled)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirGkrLayout (Chain Index gateRange)
open WhirTopFraction (Row)
noncomputable section

variable {m n k limit : ℕ} {s br ks : Setup}

def Within (endGate : ℕ) (x : Linear m) := Fits (endGate * 4) x.row.gate

theorem plus {x y : Linear m} (a : Within limit x) (b : Within limit y) :
    Within limit (add x y) := fits_append a b

theorem times (z : K) {x : Linear m} (a : Within limit x) :
    Within limit (scale z x) := fits_scaled z a

theorem sum {d : ℕ} {f : Fin d → Linear m} (a : ∀ i, Within limit (f i)) :
    Within limit (total f) := fits_joined (ts := fun i => (f i).row.gate) a

theorem product {p : MulRow m} (h : p.idx.val < limit) :
    Within limit (output p) := fits_block (by omega : p.idx.val*4+4 ≤ limit*4)

def stop (c : Chain s n m) :=
  c.stage.loc.gateBase + 5*slots s.keys + 3*(s.layers*slots s.keys)

variable (c : Chain s n m) (le : stop c ≤ limit)

include le in
theorem top (i : Row s) (j : Fin 3) :
    Within limit ((WhirTopFraction.patch s c.stage.top c.stage.loc).eqn (i,j)) := by
  let p := WhirTopFraction.product s c.stage.top c.stage.loc i
  have ok (u : Fin 5) : Within limit (output (p u)) := by
    apply product
    change c.stage.loc.gateBase + 5*i.val + u.val < limit
    have hi : i.val < slots s.keys := i.isLt
    unfold stop at le
    omega
  change Within limit (WhirTopFraction.checks _ p j)
  fin_cases j
  · exact plus (ok 2) (times _ (zeroTerms _))
  · exact plus (zeroTerms _) (ok 3)
  · exact plus (plus (ok 4) (times _ (ok 0))) (times _ (ok 1))

theorem mask (j : Index s) (w : Fin (1+3*(j.val+1)) → K) :
    Within limit (WhirGkrLayer.mask c j w) := by
  unfold WhirGkrLayer.mask
  apply sum
  intro i
  exact times _ (zeroTerms _)

include le in
theorem layer (j : Index s) (u : Fin 2) :
    Within limit ((WhirGkrLayer.patch c).eqn (j,u)) := by
  have parents (i : Row s) : Within limit (WhirGkrLayer.parent c j i) := by
    unfold WhirGkrLayer.parent WhirGkrLayer.mix
    exact plus (times _ (plus (times _ (zeroTerms _)) (times _ (zeroTerms _))))
      (times _ (plus (times _ (zeroTerms _)) (times _ (zeroTerms _))))
  have children (i : Row s) : Within limit (WhirGkrLayer.children c j i) := by
    have ok (v : Fin 3) : Within limit (output (WhirGkrLayout.product c j i v)) :=
      product ((gateRange c (j,i,v)).2.trans_le le)
    exact plus (plus (times _ (ok 0)) (times _ (ok 1))) (times _ (ok 2))
  fin_cases u
  · exact plus (plus (zeroTerms _) (sum parents)) (mask c j _)
  · exact plus (plus (zeroTerms _) (sum children)) (mask c j _)

open WhirGkrCircuit (Plan full)

theorem patch (p : Plan br ks n m k) (i : _) :
    Within (stop p.right) ((full p).eqn i) := by
  have left : stop p.left ≤ stop p.right :=
    p.gates.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rcases i with (⟨i,j⟩|⟨i,j⟩)|(⟨i,j⟩|⟨i,j⟩)
  · exact top p.left left i j
  · exact top p.right le_rfl i j
  · exact layer p.left left i j
  · exact layer p.right le_rfl i j

end
end FormalProof4FHE.HasteBoots.WhirHonestGateBounds
