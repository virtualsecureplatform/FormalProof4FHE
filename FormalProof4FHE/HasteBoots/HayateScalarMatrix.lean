module
public import FormalProof4FHE.HasteBoots.HayateTerminalRecovery

@[expose] public section
/-!
# Eight-lane matrices for the sextic scalar query

The first three scalar coordinates select the lane. The other
coordinates act by multiplication in the polynomial basis, with
columns six and seven zero. The first multiplication matrix acts
on the left of the full eight-column lane selector.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarMatrix

open HayateGoldSix (K basis)
open HayateAtomic (F V)
open HayateBase (up)
open HayatePullback (lane project)
open HayateOpening (weights)
open scoped Classical
open Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

abbrev Mat := Matrix (Fin 8) (Fin 8) F

def vector (x : K) : V := fun i =>
  if h : i.val < 6 then basis.equivFun x ⟨i.val,h⟩ else 0

def element (v : V) := ∑ i, project i * up (v i)

def Padded (v : V) := ∀ i : Fin 8, 6 ≤ i.val → v i = 0

theorem projected (x : K) (i : Fin 8) : up (vector x i) = lane x i := by
  by_cases h : i.val < 6 <;> simp [lane,vector,h,up]

theorem pad (x : K) : Padded (vector x) := by
  intro i hi
  simp [vector,show ¬ i.val < 6 by omega]

theorem read (x : K) : element (vector x) = x := by
  simp only [element,projected,HayatePullback.projection]

theorem injective : Function.Injective vector :=
  Function.LeftInverse.injective read

theorem add (x y : K) : vector x + vector y = vector (x+y) := by
  funext i
  simp only [Pi.add_apply,vector,map_add]
  split <;> simp

theorem linear (c : F) (x : K) : c • vector x = vector (x * up c) := by
  rw [mul_comm,← Algebra.smul_def]
  funext i
  simp only [Pi.smul_apply,vector,map_smul]
  split <;> simp

def columns (w : Fin 8 → K) : Mat := fun i j => vector (w j) i

theorem action (w : Fin 8 → K) (v : V) :
    columns w *ᵥ v = vector (∑ j, w j * up (v j)) := by
  funext i
  by_cases h : i.val < 6
  · have hsum (j : Fin 8) : w j * up (v j) = v j • w j := by
      rw [mul_comm,Algebra.smul_def]
    simp only [mulVec,dotProduct,columns,vector,h,↓reduceDIte,hsum,map_sum,map_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp [mulVec,dotProduct,columns,vector,h]

def multiplication (x : K) : Mat := columns fun i => x * project i

theorem multiply (x : K) (v : V) :
    multiplication x *ᵥ v = vector (x * element v) := by
  rw [multiplication,action,element,Finset.mul_sum]
  simp only [mul_assoc]

theorem extension (x y : K) : multiplication x *ᵥ vector y = vector (x*y) := by
  rw [multiply,read]

theorem unused (x : K) (i j : Fin 8) (h : 6 ≤ i.val ∨ 6 ≤ j.val) :
    multiplication x i j = 0 := by
  rcases h with h|h
  · exact pad _ _ h
  simp [multiplication,columns,project,vector,show ¬ j.val < 6 by omega]

theorem monomial (x : K) (j : Fin 8) (h : j.val < 6) :
    (fun i => multiplication x i j) = vector (x * AdjoinRoot.root HayateGoldSix.sextic ^ j.val) := by
  simp [multiplication,columns,project,h,HayateGoldSix.basis_power]

def selector (xs : List K) := columns fun i => weights xs i.val

def select (xs : List K) (v : V) := ∑ j : Fin 8, weights xs j.val * up (v j)

def mix (x : K) (bit : Bool) := if bit then x else 1-x

def initial (xs : List K) (x : K) (bit : Bool) :=
  multiplication (mix x bit) * selector xs

def later (x : K) (bit : Bool) := multiplication (mix x bit)

theorem first (xs : List K) (x : K) (bit : Bool) (v : V) :
    initial xs x bit *ᵥ v = vector (mix x bit * select xs v) := by
  rw [initial,← mulVec_mulVec,selector,action,extension]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateScalarMatrix
