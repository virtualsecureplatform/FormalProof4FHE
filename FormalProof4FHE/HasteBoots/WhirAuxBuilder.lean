module
public import FormalProof4FHE.HasteBoots.WhirLookupRegistration

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuxBuilder
open WhirGoldFour (K)
open WhirOtp (Memory pad block scaled joined eval eval_block eval_scaled eval_joined)
open WhirGateLayout (Gate Expr Circuit affine)
open WhirGateCubic (Correct)
open WhirStageWeights (usable Fits fits_append fits_scaled fits_block fits_joined eval_append)
open WhirAuxLinear (Equation)
noncomputable section

/-- The masked value and its four base-field pad coefficients. -/
structure Cell where
  value : K
  off : ℕ
  safe : off + 4 ≤ usable

def unmask (a : Memory) (x : Cell) := x.value - pad a x.off
def input (x : Cell) : Expr := ⟨x.value,scaled (-1) (block x.off)⟩

structure MulRow (m : ℕ) where
  idx : Fin (m+1)
  left : Cell
  right : Cell
  off : ℕ
  safe : off + 4 ≤ usable

structure Linear (m : ℕ) where
  row : Equation
  aux : Fits usable row.aux
  gate : Fits ((m+1)*4) row.gate

variable {m n k d : ℕ}

def gate (p : MulRow m) : Gate := ⟨input p.left,input p.right,p.off⟩

theorem zeroTerms (b : ℕ) : Fits b [] := fun _ h => False.elim (List.not_mem_nil h)

def constant (x : K) : Linear m := ⟨⟨x,[],[]⟩,zeroTerms _,zeroTerms _⟩

def cell (x : Cell) : Linear m :=
  ⟨⟨x.value,scaled (-1) (block x.off),[]⟩,fits_scaled _ (fits_block x.safe),zeroTerms _⟩

def output (p : MulRow m) : Linear m :=
  ⟨⟨0,scaled (-1) (block p.off),block (p.idx.val*4)⟩,
    fits_scaled _ (fits_block p.safe),fits_block (by have h := p.idx.isLt; omega)⟩

def add (x y : Linear m) : Linear m :=
  ⟨⟨x.row.constant + y.row.constant,x.row.aux ++ y.row.aux,x.row.gate ++ y.row.gate⟩,
    fits_append x.aux y.aux,fits_append x.gate y.gate⟩

def scale (c : K) (x : Linear m) : Linear m :=
  ⟨⟨c*x.row.constant,scaled c x.row.aux,scaled c x.row.gate⟩,
    fits_scaled _ x.aux,fits_scaled _ x.gate⟩

def total (xs : Fin d → Linear m) : Linear m :=
  ⟨⟨∑ i, (xs i).row.constant,joined (fun i => (xs i).row.aux),joined (fun i => (xs i).row.gate)⟩,
    fits_joined (fun i => (xs i).aux),fits_joined (fun i => (xs i).gate)⟩

variable (a g : Memory)
def value (x : Linear m) := x.row.value a g

theorem read_input (x : Cell) : affine a (input x) = unmask a x := by
  simp only [affine,input,eval_scaled,eval_block,neg_one_mul,unmask,sub_eq_add_neg]

theorem read_cell (x : Cell) : value a g (cell (m := m) x) = unmask a x := by
  have nil : eval g [] = 0 := rfl
  simp only [value,cell,Equation.value,eval_scaled,eval_block,neg_one_mul,nil,add_zero,unmask,sub_eq_add_neg]

theorem read_constant (x : K) : value a g (constant (m := m) x) = x := by
  have nil (w : Memory) : eval w [] = 0 := rfl
  simp only [value,constant,Equation.value,nil,add_zero]

theorem read_add (x y : Linear m) : value a g (add x y) = value a g x + value a g y := by
  simp only [value,add,Equation.value,eval_append]
  ring

theorem read_scale (c : K) (x : Linear m) : value a g (scale c x) = c * value a g x := by
  simp only [value,scale,Equation.value,eval_scaled,mul_add]

theorem read_total (xs : Fin d → Linear m) : value a g (total xs) = ∑ i, value a g (xs i) := by
  simp only [value,total,Equation.value,eval_joined,Finset.sum_add_distrib]

theorem read_output {c : Circuit n m k} (ok : Correct c a g)
    (p : MulRow m) (atRow : c.gates p.idx = gate p) :
    value a g (output p) = unmask a p.left * unmask a p.right := by
  have h := ok p.idx
  rw [atRow] at h
  simp only [gate,read_input] at h
  simp only [value,output,Equation.value,eval_scaled,eval_block,zero_add,neg_one_mul,h]
  ring

open WhirMultiplicity (Lookup circuit equations)

structure CheckedGate where
  row : Gate
  left : Fits usable row.a.terms
  right : Fits usable row.b.terms
  mask : row.offset + 4 ≤ usable

def checked (p : MulRow m) : CheckedGate :=
  ⟨gate p,fits_scaled _ (fits_block p.left.safe),fits_scaled _ (fits_block p.right.safe),p.safe⟩

/-- Indices refer to the full circuit, including the surrounding stages. -/
structure Patch (I J : Type) (n m : ℕ) where
  mul : I → MulRow m
  pos : J → Fin n
  eqn : J → Linear m

variable {I J : Type} (p : Patch I J n m) (l : Lookup n m k)

structure Disjoint : Prop where
  gates : Function.Injective (fun i => (p.mul i).idx)
  rows : Function.Injective p.pos
  br : ∀ j, p.pos j ≠ l.brIndex
  ks : ∀ j, p.pos j ≠ l.ksIndex

def patchedGate := Function.extend (fun i => (p.mul i).idx) (fun i => checked (p.mul i))
  (fun i => CheckedGate.mk (l.template.gates i) (l.template.a i) (l.template.b i) (l.template.mask i))

def patchedRow := Function.extend p.pos p.eqn (fun j =>
  Linear.mk (l.template.equations j) (l.template.aux j) (l.template.gate j))

def install : Lookup n m k :=
  { l with template := { l.template with
      gates := fun i => (patchedGate p l i).row
      equations := fun j => (patchedRow p l j).row
      a := fun i => (patchedGate p l i).left
      b := fun i => (patchedGate p l i).right
      mask := fun i => (patchedGate p l i).mask
      aux := fun j => (patchedRow p l j).aux
      gate := fun j => (patchedRow p l j).gate } }

theorem installed_gate (h : Disjoint p l) (i : I) :
    (circuit (install p l)).gates (p.mul i).idx = gate (p.mul i) := by
  change (patchedGate p l (p.mul i).idx).row = _
  unfold patchedGate
  rw [h.gates.extend_apply]
  rfl

theorem installed_row (h : Disjoint p l) (j : J) :
    (circuit (install p l)).equations (p.pos j) = (p.eqn j).row := by
  change equations (install p l) _ = _
  rw [equations,ite_eq_right (show p.pos j ≠ (install p l).brIndex from h.br j),
    ite_eq_right (show p.pos j ≠ (install p l).ksIndex from h.ks j)]
  change (patchedRow p l (p.pos j)).row = _
  rw [patchedRow,h.rows.extend_apply]

def Holds :=
  (∀ i, value a g (output (p.mul i)) =
      unmask a (p.mul i).left * unmask a (p.mul i).right) ∧
  ∀ j, value a g (p.eqn j) = 0

theorem holds (h : Disjoint p l)
    (ok : Correct (circuit (install p l)) a g)
    (zero : ∀ i, ((circuit (install p l)).equations i).value a g = 0) :
    Holds a g p := by
  refine ⟨fun i => read_output a g ok _ (installed_gate p l h i),fun j => ?_⟩
  have hz := zero (p.pos j)
  rw [installed_row p l h] at hz
  exact hz
end
end FormalProof4FHE.HasteBoots.WhirAuxBuilder
