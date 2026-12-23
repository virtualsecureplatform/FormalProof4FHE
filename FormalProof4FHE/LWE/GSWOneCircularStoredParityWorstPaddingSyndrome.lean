import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFiberCharge

/-! # A modular subset-sum observation of the complete correlated error vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

def syndrome (A : MatA) (U : MatE) (x : ErrorInput k) : NoiseT :=
  A *ᵥ binaryEmbed x.1 + U *ᵥ shiftedError k x.1 x.2

noncomputable def basis (A : MatA) (U : MatE) : Coefficients k :=
  Matrix.of.symm (U⁻¹ * A)

noncomputable def basisEquiv (U : MatE) (hu : IsUnit U) : (MatA) ≃ Coefficients k where
  toFun A := basis k A U
  invFun C := U * Matrix.of C
  left_inv A := by
    simp only [basis,Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mul]
  right_inv C := by
    have h : U⁻¹ * (U * Matrix.of C) = Matrix.of C := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
        Matrix.one_mul]
    simp only [basis,h,Equiv.symm_apply_apply]

theorem dot_form (A : MatA) (s : VectorT) (p : Edge k) :
    (A *ᵥ s) p = dotProduct s (Matrix.of.symm A p) := by
  exact dotProduct_comm _ _

theorem syndrome_eq (A : MatA) (U : MatE) (hu : IsUnit U) (x : ErrorInput k) :
    U⁻¹ *ᵥ syndrome k A U x = compressed k (basis k A U) x := by
  rw [syndrome,mulVec_add,mulVec_mulVec,mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),one_mulVec]
  funext p
  simp only [compressed,basis,Pi.add_apply,dot_form]

noncomputable def preimage (g : System k → Secret k) (A : MatA) (U : MatE)
    (z : NoiseT) : ErrorInput k :=
  let C := basis k A U
  let V₀ := asSystem k C (U⁻¹ *ᵥ z)
  let s := g V₀
  (s,fun p ↦ residual k s (productBit k s p) (V₀ p))

theorem preimage_correct (g : System k → Secret k) (A : MatA) (U : MatE) (hu : IsUnit U)
    (b : ℕ) (hg : decodes k g b (basis k A U)) (x : ErrorInput k)
    (he : ∀ j, (mag (x.2 j)).natAbs ≤ b) :
    preimage k g A U (syndrome k A U x) = x := by
  have h : asSystem k (basis k A U) (U⁻¹ *ᵥ syndrome k A U x) =
      equations k (basis k A U) x.1 x.2 := by
    rw [syndrome_eq k A U hu]
    funext p
    simp only [asSystem,compressed,shiftedError,equations,add_assoc]
  simp only [preimage,h,hg x.1 x.2 he]
  refine Prod.ext rfl ?_
  funext p
  simp only [residual,equations,add_sub_cancel_left]

theorem projected_range {Y₁ : Type} [DecidableEq Y₁] (b : ℕ)
    (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (A : MatA) (U : MatE) (hu : IsUnit U)
    (F : Finset (ErrorInput k)) (hf : ∀ x ∈ F, ∀ p, (mag (x.2 p)).natAbs ≤ b)
    (f : ErrorInput k → Y₁) (π : Y₁ → (NoiseT))
    (hπ : ∀ x ∈ F, π (f x) = syndrome k A U x) :
    F.card ≤ (F.image f).card * (cap k - 1) := by
  apply image_lower k b hc (basis k A U) F hf f (fun y ↦ U⁻¹ *ᵥ π y)
  intro x hx
  rw [hπ x hx,syndrome_eq k A U hu]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
