import FormalProof4FHE.LWE.GSWOneCircularNativeBiasQueries

/-! # Boolean cubes and the Gowers moment -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCube
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open Parity (walsh flipBy)
variable {n r : ℕ}
local notation "Layout" => Fin n → Bits r
local notation "Fn" => Bits n → ℝ

def zeroBits (r : ℕ) : Bits r := fun _ ↦ false

def cons : Bool × Bits r ≃ Bits (r+1) := Fin.consEquiv (fun _ ↦ Bool)

def adjoin : Bits n × (Layout) ≃ (Fin n → Bits (r+1)) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Bool) (fun _ ↦ Bits r)).symm.trans
    (Equiv.piCongrRight fun _ ↦ cons)

def testBit (w a : Bits r) := decide (walsh w a = -1)

def corner (A : Layout) (s : Bits n) (w : Bits r) : Bits n :=
  fun i ↦ s i ^^ testBit w (A i)

theorem origin (A : Layout) (s : Bits n) : corner A s (zeroBits r) = s := by
  funext i
  simp [corner,testBit,walsh,zeroBits,Parity.bitSign]

theorem test_cons (b c : Bool) (w a : Bits r) :
    testBit (cons (b,w)) (cons (c,a)) = ((b && c) ^^ testBit w a) := by
  have he : walsh (cons (b,w)) (cons (c,a)) = Parity.bitSign (b && c) * walsh w a := by
    rw [walsh,Fin.prod_univ_succ]
    rfl
  unfold testBit
  rw [he]
  rcases Parity.unit w a with h|h <;> cases b <;> cases c <;> norm_num [Parity.bitSign,h]

theorem extend (A : Layout) (s u : Bits n) (w : Bits r) (b : Bool) :
    corner (adjoin (u,A)) s (cons (b,w)) =
      if b then Parity.combine u (corner A s w) else corner A s w := by
  funext i
  change (s i ^^ testBit (cons (b,w)) (cons (u i,A i))) = _
  rw [test_cons]
  cases b <;> simp [corner,Parity.combine,Bool.xor_left_comm]

noncomputable def cube (f : Fn) (A : Layout) (s : Bits n) :=
  ∏ w, f (corner A s w)

def derivative (u : Bits n) (f : Fn) := fun s ↦ f s * f (Parity.combine u s)

theorem cube_succ (f : Fn) (A : Layout) (u s : Bits n) :
    cube f (adjoin (u,A)) s = cube (derivative u f) A s := by
  unfold cube
  rw [← Equiv.prod_comp cons,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]
  simp only [extend,ite_true,Bool.false_eq_true,ite_false,derivative,Finset.prod_mul_distrib]

theorem cube_mul (f g : Fn) (A : Layout) (s : Bits n) :
    cube (fun x ↦ f x * g x) A s = cube f A s * cube g A s := by
  exact Finset.prod_mul_distrib

theorem cube_zero (f : Fn) (A : Fin n → Bits 0) (s : Bits n) :
    cube f A s = f s := by
  unfold cube
  rw [Fintype.prod_eq_single (zeroBits 0),origin]
  exact fun w hw ↦ False.elim (hw (Subsingleton.elim _ _))

noncomputable def moment (r : ℕ) (f : Fn) :=
  𝔼 A : Fin n → Bits r, 𝔼 s, cube f A s

theorem recursion (f : Fn) : moment (r+1) f = 𝔼 u, moment r (derivative u f) := by
  have h := Fintype.expect_equiv (adjoin (n := n) (r := r))
    (fun p ↦ 𝔼 s, cube (derivative p.1 f) p.2 s)
    (fun A ↦ 𝔼 s, cube f A s) (fun ⟨u,A⟩ ↦ by simp only [cube_succ])
  rw [← Finset.univ_product_univ,Finset.expect_product] at h
  exact h.symm

theorem square (f : Fn) :
    (𝔼 s, f s)^2 = 𝔼 u, 𝔼 s, derivative u f s := by
  rw [Finset.expect_comm,sq,Finset.expect_mul]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_expect]
  symm
  apply Fintype.expect_equiv (flipBy s)
  intro u
  have he : Parity.combine u s = flipBy s u := by
    funext i
    exact Bool.xor_comm _ _
  rw [derivative,he]

theorem mean_power {X : Type} [Fintype X] [Nonempty X] (k : ℕ) (f : X → ℝ) :
    (𝔼 x, f x)^(2^k) ≤ 𝔼 x, (f x)^(2^k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ' 2 k,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (square_mean Finset.univ_nonempty f) _).trans
      (ih _)

theorem power_le (f : Fn) : (𝔼 s, f s)^(2^r) ≤ moment r f := by
  induction r generalizing f with
  | zero => simp [moment,cube_zero]
  | succ r ih =>
    rw [recursion,pow_succ',pow_mul,square]
    exact (mean_power _ _).trans (Finset.expect_le_expect fun _ _ ↦ ih _)

theorem moment_nonneg (f : Fn) : 0 ≤ moment (r+1) f := by
  refine le_trans ?_ (power_le f)
  rw [pow_succ,pow_mul]
  exact sq_nonneg _

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube
