module
public import FormalProof4FHE.HasteBoots.WhirAuxBuilder

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTopFraction
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirAuxBuilder (Cell MulRow Linear unmask output scale add cell constant value
  read_add read_constant read_scale read_cell Patch Holds)
open WhirStageWeights (usable)
open WhirLookupRegistration (Setup register Draws)
open WhirLookupTop (Top first)
open WhirLookupLayout (slots length)
open WhirMultiProof (extValue)
open WhirDeltaGroups (Separated groupLhs)
open WhirMultiplicity (rhs)
noncomputable section

/-- The three cross products are followed by the inverse and sum checks. -/
structure Fraction where
  p0 : Cell
  p1 : Cell
  q0 : Cell
  q1 : Cell
  sum : Cell
  den : Cell
  inv : Cell

variable {m n : ℕ} (x : Fraction)
def left : Fin 5 → Cell := ![x.p0,x.p1,x.q0,x.den,x.sum]
def right : Fin 5 → Cell := ![x.q1,x.q0,x.q1,x.inv,x.den]

def checks (p : Fin 5 → MulRow m) : Fin 3 → Linear m :=
  ![add (output (p 2)) (scale (-1) (cell x.den)),
    add (constant (-1)) (output (p 3)),
    add (add (output (p 4)) (scale (-1) (output (p 0)))) (scale (-1) (output (p 1)))]

variable (a g : Memory)

def rational := unmask a x.p0 / unmask a x.q0 + unmask a x.p1 / unmask a x.q1

structure Valid : Prop where
  den : unmask a x.den = unmask a x.q0 * unmask a x.q1
  inv : unmask a x.inv = (unmask a x.den)⁻¹
  nz0 : unmask a x.q0 ≠ 0
  nz1 : unmask a x.q1 ≠ 0
  sum : unmask a x.sum = rational x a

theorem fraction {F : Type} [Field F] (p₀ p₁ q₀ q₁ s d z : F)
    (hd : q₀*q₁ + -1*d = 0) (hz : -1 + d*z = 0)
    (hs : s*d + -1*(p₀*q₁) + -1*(p₁*q₀) = 0) :
    d = q₀*q₁ ∧ z = d⁻¹ ∧ q₀ ≠ 0 ∧ q₁ ≠ 0 ∧ s = p₀/q₀ + p₁/q₁ := by
  have den : d = q₀*q₁ := by linear_combination -hd
  have one : d*z = 1 := by linear_combination hz
  have ne : d ≠ 0 := left_ne_zero_of_mul (show d*z ≠ 0 by rw [one]; exact one_ne_zero)
  have inv : z = d⁻¹ := mul_left_cancel₀ ne (one.trans (mul_inv_cancel₀ ne).symm)
  rw [den] at ne hs
  have n0 := left_ne_zero_of_mul ne
  have n1 := right_ne_zero_of_mul ne
  refine ⟨den,inv,n0,n1,?_⟩
  field_simp
  linear_combination hs

theorem valid (p : Fin 5 → MulRow m)
    (mul : ∀ j, value a g (output (p j)) = unmask a (left x j) * unmask a (right x j))
    (eq : ∀ j, value a g (checks x p j) = 0) : Valid x a := by
  have hd := eq 0
  have hi := eq 1
  have hs := eq 2
  change value a g (add (add (output (p 4)) (scale (-1) (output (p 0)))) (scale (-1) (output (p 1)))) = 0 at hs
  simp only [checks,Matrix.cons_val_zero,Matrix.cons_val_one,
    read_add,read_scale,read_constant,read_cell,mul] at hd hi hs
  obtain ⟨d,i,l,r,s⟩ := fraction (unmask a x.p0) (unmask a x.p1) (unmask a x.q0)
    (unmask a x.q1) (unmask a x.sum) (unmask a x.den) (unmask a x.inv) hd hi hs
  exact ⟨d,i,l,r,s⟩

variable (s : Setup)
abbrev Row := Fin (slots s.keys)
abbrev Data := Top (slots s.keys)
def start := first s.off (length s.keys) s.layers
def masks := start s + 28*slots s.keys

structure Placement (n m : ℕ) where
  gateBase : ℕ
  eqBase : ℕ
  gates : gateBase + 5*slots s.keys ≤ m+1
  equations : eqBase + 3*slots s.keys ≤ n
  space : masks s + 20*slots s.keys ≤ usable

def slot (i : Row s) (j : Fin 7) (z : K) : Cell :=
  ⟨z,start s + 28*i.val + 4*j.val,by
    have h : start s + 28*slots s.keys ≤ usable := s.fits
    have hi := i.isLt
    omega⟩

variable (t : Data s)
def cells (i : Row s) : Fraction :=
  ⟨slot s i 0 (extValue (t.evals i 0)),slot s i 1 (extValue (t.evals i 1)),
   slot s i 2 (extValue (t.evals i 2)),slot s i 3 (extValue (t.evals i 3)),
   slot s i 4 (extValue (t.sums i)),slot s i 5 (extValue (t.dens i)),
   slot s i 6 (extValue (t.invs i))⟩

variable (loc : Placement s n m)
def product (i : Row s) (j : Fin 5) : MulRow m :=
  ⟨⟨loc.gateBase + 5*i.val + j.val,by have h := loc.gates; have le := i.isLt; omega⟩,
    left (cells s t i) j,right (cells s t i) j,masks s + 20*i.val + 4*j.val,by
    have h := loc.space; have le := i.isLt; omega⟩

def position (i : Row s) (j : Fin 3) : Fin n :=
  ⟨loc.eqBase + 3*i.val + j.val,by have h := loc.equations; have le := i.isLt; omega⟩

def patch : Patch (Row s × Fin 5) (Row s × Fin 3) n m :=
  ⟨fun i => product s t loc i.1 i.2,fun i => position s loc i.1 i.2,
   fun i => checks (cells s t i.1) (product s t loc i.1) i.2⟩

theorem sound (h : Holds a g (patch s t loc)) (i : Row s) : Valid (cells s t i) a :=
  valid _ a g (product s t loc i) (fun j => h.1 (i,j)) (fun j => h.2 (i,j))


theorem distinct_mul : Function.Injective (fun i => ((patch s t loc).mul i).idx) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ eq
  have same : loc.gateBase + 5*i.val + j.val = loc.gateBase + 5*u.val + v.val :=
    congrArg Fin.val eq
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem distinct_eq : Function.Injective (patch s t loc).pos := by
  rintro ⟨i,j⟩ ⟨u,v⟩ eq
  have same : loc.eqBase + 3*i.val + j.val = loc.eqBase + 3*u.val + v.val :=
    congrArg Fin.val eq
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

def registration (ds : Draws s) (z : K) := register s ds (fun i => extValue (t.sums i)) z

def combined (j : Fin (WhirLookupLayout.count s.keys)) :=
  ∑ i : Row s, if WhirLookupLayout.assignment s.keys i = j then rational (cells s t i) a else 0

theorem regroup (ds : Draws s) (z : K) (validRows : ∀ i, Valid (cells s t i) a)
    (j : Fin (WhirLookupLayout.count s.keys)) :
    groupLhs (registration s t ds z) a j = combined a s t j := by
  unfold groupLhs combined
  refine Finset.sum_congr rfl ?_
  intro i _
  exact congrArg (fun v => if WhirLookupLayout.assignment s.keys i = j then v else 0)
    (validRows i).sum

structure Result (ds : Draws s) (z : K) (mult : Memory) : Prop where
  fractions : ∀ i, Valid (cells s t i) a
  identity : ∀ j, rhs (registration s t ds z) a mult j = combined a s t j

theorem result (ds : Draws s) (z : K) (mult : Memory) (stage : Fin 4)
    (h : Holds a g (patch s t loc)) (sep : Separated (registration s t ds z) stage a mult) :
    Result a s t ds z mult := by
  have good := sound a g s t loc h
  exact ⟨good,fun j => (sep.2 j).trans (regroup a s t ds z good j)⟩

end
end FormalProof4FHE.HasteBoots.WhirTopFraction
