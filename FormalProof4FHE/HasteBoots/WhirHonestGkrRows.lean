module
public import FormalProof4FHE.HasteBoots.WhirHonestSeparation

@[expose] public section
/-! Converse to the top fraction and layer endpoint checks.
The gate assignment supplies the products, independently of row validity. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGkrRows
open WhirOtp (Memory)
open WhirAuxBuilder (Patch MulRow value output unmask read_add read_scale read_constant
  read_cell read_total read_output installed_gate)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Fraction left right checks rational cells Row)
open WhirGkrLayer (Endpoints read_parent read_mask cross children)
open WhirGkrLayout (Chain Index product)
open WhirGkrCircuit (Plan spec full design allRows)
open WhirMultiplicity (circuit)
noncomputable section

variable {n m k : ℕ} {s br ks : Setup} (a g : Memory)

theorem fraction (x : Fraction) (p : Fin 5 → MulRow m) (ok : WhirTopFraction.Valid x a)
    (mul : ∀ j, value a g (output (p j)) = unmask a (left x j) * unmask a (right x j))
    (j : Fin 3) : value a g (checks x p j) = 0 := by
  have nz := mul_ne_zero ok.nz0 ok.nz1
  fin_cases j
  · change value a g (WhirAuxBuilder.add (output (p 2))
      (WhirAuxBuilder.scale (-1) (WhirAuxBuilder.cell x.den))) = 0
    rw [read_add,read_scale,read_cell,mul,ok.den]
    change unmask a x.q0 * unmask a x.q1 + -1 * _ = 0
    ring
  · rw [show checks x p (⟨1,by decide⟩ : Fin 3) =
      WhirAuxBuilder.add (WhirAuxBuilder.constant (-1)) (output (p 3)) from rfl,
      read_add,read_constant,mul]
    change -1 + unmask a x.den * unmask a x.inv = 0
    rw [ok.inv,ok.den,mul_inv_cancel₀ nz,neg_add_cancel]
  · change value a g (WhirAuxBuilder.add (WhirAuxBuilder.add (output (p 4))
      (WhirAuxBuilder.scale (-1) (output (p 0)))) (WhirAuxBuilder.scale (-1) (output (p 1)))) = 0
    simp only [read_add,read_scale,mul]
    change unmask a x.sum * unmask a x.den + -1 * (unmask a x.p0 * unmask a x.q1) +
      -1 * (unmask a x.p1 * unmask a x.q0) = 0
    rw [ok.sum,rational,ok.den]
    have h0 := ok.nz0
    have h1 := ok.nz1
    field_simp
    ring

def Products {I J : Type} (p : Patch I J n m) :=
  ∀ i, value a g (output (p.mul i)) = unmask a (p.mul i).left * unmask a (p.mul i).right

variable (c : Chain s n m)

def Top := ∀ i, WhirTopFraction.Valid (cells s c.stage.top i) a

theorem top (ok : Top a c)
    (mul : Products a g (WhirTopFraction.patch s c.stage.top c.stage.loc)) (i : Row s) (j : Fin 3) :
    value a g ((WhirTopFraction.patch s c.stage.top c.stage.loc).eqn (i,j)) = 0 :=
  fraction a g _ (WhirTopFraction.product s c.stage.top c.stage.loc i) (ok i)
    (fun u => mul (i,u)) j

theorem layer (mul : Products a g (WhirGkrLayer.patch c)) (j : Index s) (ok : Endpoints c j a)
    (u : Fin 2) : value a g ((WhirGkrLayer.patch c).eqn (j,u)) = 0 := by
  have computed (i : Row s) :
      value a g (children c j i) = WhirGkrLayout.eqValue c j * cross c j i a := by
    have h (v : Fin 3) : value a g (output (product c j i v)) =
        unmask a (product c j i v).left * unmask a (product c j i v).right := mul (j,i,v)
    simp only [children,read_add,read_scale,h,cross,mul_add,← mul_assoc]
    rfl
  fin_cases u
  · change value a g (WhirGkrLayer.startEq c j) = 0
    have start := ok.initial
    rw [← Finset.mul_sum,WhirGateMask.boolean_sum] at start
    rw [WhirGkrLayer.startEq,read_add,read_add,read_constant,read_total,read_mask]
    simp only [read_parent,start]
    ring
  · change value a g (WhirGkrLayer.endEq c j) = 0
    rw [WhirGkrLayer.endEq,read_add,read_add,read_constant,read_total,read_mask]
    simp only [computed,← Finset.mul_sum,ok.terminal]
    ring

structure Trace : Prop where
  top : Top a c
  layers : ∀ j, Endpoints c j a

theorem rows (p : Plan br ks n m k) (l : Trace a p.left) (r : Trace a p.right)
    (correct : WhirGateCubic.Correct (circuit (spec p)) a g)
    (j : _) : value a g ((full p).eqn j) = 0 := by
  have h : Products a g (full p) := fun i => read_output a g correct _
    (installed_gate _ _ (allRows p) i)
  rcases j with (⟨i,u⟩|⟨i,u⟩)|(⟨i,u⟩|⟨i,u⟩)
  · exact top a g p.left l.top (fun t => h (.inl (.inl t))) i u
  · exact top a g p.right r.top (fun t => h (.inl (.inr t))) i u
  · exact layer a g p.left (fun t => h (.inr (.inl t))) i (l.layers i) u
  · exact layer a g p.right (fun t => h (.inr (.inr t))) i (r.layers i) u

end
end FormalProof4FHE.HasteBoots.WhirHonestGkrRows
