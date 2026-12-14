module
public import FormalProof4FHE.HasteBoots.WhirGkrLayout

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrLayer
open WhirGoldFour (K)
open WhirOtp (Memory eval pad block eval_block)
open WhirAuxBuilder (Cell Linear unmask add cell scale output constant total zeroTerms value
  read_add read_total read_constant read_scale read_cell Patch Holds)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrLayout (Chain Index Layer Products Equations product rowAt previous child maskBase
  maskFits point claim eqValue Checks)
open WhirGateLayout (ew sw maskValue)
open WhirGateMask (Cube)
open WhirStageWeights (fits_block usable)
open WhirGateSteps (boolean horner)
noncomputable section

variable {s : Setup} {m n : ℕ}
variable (c : Chain s n m) (j : Index s) (i : Row s)

def weightP := (c.layers j).alpha ^ (2*i.val)
def weightQ := (c.layers j).alpha ^ (2*i.val+1)

def mix (x y : Cell) : Linear m :=
  add (scale (1-point c j 0) (cell x)) (scale (point c j 0) (cell y))

def parent : Linear m :=
  let row := previous c j i
  add (scale (weightP c j i) (mix c j (row 0) (row 1)))
      (scale (weightQ c j i) (mix c j (row 2) (row 3)))

def children : Linear m :=
  let p := product c j i
  let ep := eqValue c j * weightP c j i
  let eq := eqValue c j * weightQ c j i
  add (add (scale ep (output (p 0))) (scale ep (output (p 1)))) (scale eq (output (p 2)))

def coeff (s : Setup) (j : Index s) (u : Fin (1+3*(j.val+1))) : Linear m :=
  ⟨⟨0,block (maskBase s j + u.val*4),[]⟩,fits_block (by
    have h := maskFits s j
    omega),zeroTerms _⟩

def mask (weights : Fin (1+3*(j.val+1)) → K) : Linear m :=
  total fun u => scale (c.zk * weights u) (coeff s j u)

def startEq := add (add (constant (-(claim c j 0))) (total (parent c j)))
  (mask c j (sw (k := j.val+1)))

def endEq := add (add (constant (-(claim c j (j.val+1)))) (total (children c j)))
  (mask c j (ew (c.layers j).rho))

def patch : Patch (Products s) (Equations s) n m :=
  ⟨fun x => product c x.1 x.2.1 x.2.2,rowAt c,fun x => ![startEq c x.1,endEq c x.1] x.2⟩

variable (a g : Memory)

def lerp (x y : Cell) := (1-point c j 0)*unmask a x + point c j 0*unmask a y
def folded :=
  let p := previous c j i
  weightP c j i * lerp c j a (p 0) (p 1) + weightQ c j i * lerp c j a (p 2) (p 3)

def cross :=
  let v := fun u => unmask a (child c j i u)
  weightP c j i * (v 0 * v 3 + v 1 * v 2) + weightQ c j i * (v 2 * v 3)

theorem read_parent : value a g (parent c j i) = folded c j i a := by
  simp only [parent,folded,mix,lerp,read_add,read_scale,read_cell]

theorem read_coeff (s : Setup) (j : Index s) (u : Fin (1+3*(j.val+1))) :
    value a g (coeff (m := m) s j u) = pad a (maskBase s j + u.val*4) := by
  have zero : eval g [] = 0 := rfl
  simp only [value,coeff,WhirAuxLinear.Equation.value,zero,eval_block,zero_add,add_zero]

theorem read_mask (w : Fin (1+3*(j.val+1)) → K) :
    value a g (mask c j w) = c.zk * maskValue a (maskBase s j) w := by
  simp only [mask,read_total,read_scale,read_coeff,maskValue,Finset.mul_sum,mul_assoc]

theorem read_children (ok : Holds a g (patch c)) :
    value a g (children c j i) = eqValue c j * cross c j i a := by
  have h (u : Fin 3) : value a g (output (product c j i u)) =
      unmask a (product c j i u).left * unmask a (product c j i u).right := ok.1 (j,i,u)
  simp only [children,read_add,read_scale,h,cross,mul_add,← mul_assoc]
  rfl

structure Endpoints : Prop where
  initial : claim c j 0 = (∑ t, folded c j t a) +
    ∑ b : Cube (j.val+1), c.zk * maskValue a (maskBase s j) (ew (WhirGateMask.point b))
  terminal : claim c j (j.val+1) = eqValue c j * (∑ t, cross c j t a) +
    c.zk * maskValue a (maskBase s j) (ew (c.layers j).rho)

theorem endpoints (ok : Holds a g (patch c)) : Endpoints c j a := by
  have left : value a g (startEq c j) = 0 := ok.2 (j,0)
  have right : value a g (endEq c j) = 0 := ok.2 (j,1)
  rw [startEq,read_add,read_add,read_constant,read_total,read_mask] at left
  rw [endEq,read_add,read_add,read_constant,read_total,read_mask] at right
  simp only [read_parent] at left
  simp only [fun t => read_children c j t a g ok,← Finset.mul_sum] at right
  constructor
  · rw [← Finset.mul_sum,WhirGateMask.boolean_sum]
    linear_combination -left
  · linear_combination -right

end
end FormalProof4FHE.HasteBoots.WhirGkrLayer
