import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenGraph

/-! # Boolean gates for the binary column operations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

namespace Eigen
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
variable {I : Type} [Fintype I]
local notation "K₂" => ZMod 2
local notation "Vec" => I → K₂
local notation "Op" => (I → K₂) →ₗ[K₂] (I → K₂)
local notation "Cols" => I → I → K₂
local notation "State" => (I → I → K₂) × (I → I → K₂)

variable {X : Type} {S : Signals X} {a b : ℕ}
local notation "n₀" => Fintype.card I
local notation "Mat" => Matrix I I K₂

def flag (x : K₂) := decide (x ≠ 0)

def Bit (S : Signals X) (f : X → K₂) (a : ℕ) := Builds S {fun x ↦ flag (f x)} a

theorem bit_const (S : Signals X) (z : K₂) : Bit S (fun _ ↦ z) 0 :=
  Builds.constant _ _

theorem bit_op {f g : X → K₂} (hf : Bit S f a) (hg : Bit S g b) (φ : K₂ → K₂ → K₂) :
    Bit S (fun x ↦ φ (f x) (g x)) (a+b+1) := by
  let lift := fun b : Bool ↦ if b then (1:K₂) else 0
  have he : ∀ t, lift (flag t) = t := by unfold lift flag; decide
  simpa only [Bit,he] using! combine hf hg (fun x y ↦ flag (φ (lift x) (lift y)))

theorem bit_if {f g : X → K₂} {t : X → Bool}
    (ht : Builds S {t} b) (hf : Bit S f 0) (hg : Bit S g 0) :
    Bit S (fun x ↦ if t x then f x else g x) (b+1+(b+1)+1) := by
  have he (x : X) : flag (if t x then f x else g x) =
      ((t x && flag (f x)) || ((!t x) && flag (g x))) := by cases t x <;> simp
  simp only [Bit,he]
  exact combine (combine ht hf (· && ·)) (combine ht hg (fun u v ↦ !u && v)) (· || ·)

omit [Fintype I] in
theorem bit_sum (f : I → X → K₂) (h : ∀ i, Bit S (f i) a) (L : Finset I) :
    Bit S (fun x ↦ ∑ i ∈ L, f i x) (L.card*(a+1)) := by
  classical
  induction L using Finset.induction_on with
  | empty => simpa using bit_const S 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact Builds.budget (bit_op (h i) ih (· + ·)) (by omega)

def MatrixReady (S : Signals X) (A : X → Mat) :=
  ∀ i j, Bit S (fun x ↦ A x i j) 0

def ColsReady (S : Signals X) (B : X → Cols) :=
  ∀ j i, Bit S (fun x ↦ B x j i) 0

theorem mat_vec {A : X → Mat} {v : X → Vec}
    (ha : MatrixReady S A) (hv : ∀ i, Bit S (fun x ↦ v x i) b) (i : I) :
    Bit S (fun x ↦ (A x).mulVecLin (v x) i) (n₀*(0+b+1+1)) := by
  simpa only [Finset.card_univ,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using!
    bit_sum _ (fun l ↦ bit_op (ha i l) (hv l) (· * ·)) Finset.univ

theorem save_bank {J : Type} [Fintype J] {f : J → X → Bool} {T : Signals X}
    (h : ∀ j, Builds S {f j} a) (ht : Builds (S ∪ Set.range f) T b) :
    Builds S T (Fintype.card J * a + b) := by
  simpa only [zero_add] using
    ((Builds.wires (Set.Subset.rfl : S ⊆ S)).parallel (bank f h)).series ht

theorem bit_more {T : Signals X} (h : S ⊆ T) {f : X → K₂} (hf : Bit S f 0) :
    Bit T f 0 := Builds.series (Builds.wires h) hf

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
