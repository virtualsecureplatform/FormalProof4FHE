import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLowTest

/-! # Polynomial Boolean cost of public product recognition -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation
local notation "ww" => (w+w)

theorem residual_gates (g : System k → Secret k) (a : ℕ)
    (hg : ∀ i, Builds (systemWires k) {fun X ↦ g X i} a) (j : Edge k) :
    Has (systemWires k) ww (fun X ↦ residual k (g X) (productBit k (g X) j) (X j))
      (residueCost N ww a) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hv (i : Fin N) : Has (systemWires k) ww (fun X ↦
      binaryEmbed (g X) i * (X j).1 i) (ww*(a+0+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    exact IntervalCover.Circuit.Gates.Validation.select (hg i) (system_mask k j i)
  have ha := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ha
  have ht : Has (systemWires k) ww (fun X ↦ embedDigit k (productBit k (g X) j))
      (ww*(a+a+1+0+1)) := by
    have he (s : Secret k) : embedDigit k (productBit k s j) =
        if s j.val.1 && s j.val.2 then embedDigit k 1 else 0 := by
      cases h₁ : s j.val.1 <;> cases h₂ : s j.val.2 <;>
        simp [productBit,binaryEmbed,h₁,h₂]
    simp only [he]
    exact IntervalCover.Circuit.Gates.Validation.select (a := 0) (b := a+a+1)
      (combine (hg j.val.1) (hg j.val.2) (· && ·)) (constant (embedDigit k 1))
  simp only [residual,sub_eq_add_neg]
  exact (plus hq (system_body k j) (negate hq (plus hq ha ht))).budget
    (by unfold residueCost; omega)

noncomputable def testCost (J : Polynomial ℕ) :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  let u := l*(4*l+2)
  let c := size*(l*(J+0+1)+u) + l*(J+J+1+0+1) + u + l*(2*u) + u + l
  size*size*(c+c+1+1)

theorem accepts_gates (hk : 1 ≤ k) (g : System k → Secret k) (J : Polynomial ℕ)
    (hg : ∀ i, Builds (systemWires k) {fun X ↦ g X i} (J.eval k)) (b : ℕ) :
    Builds (systemWires k) {accepts k g b} ((testCost J).eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have h := every (fun j X ↦ (mag (residual k (g X) (productBit k (g X) j) (X j))).natAbs ≤ b)
    (fun j ↦ interval hq (residual_gates k g _ hg j) b)
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  have ht : accepts k g b = fun X ↦ decide (∀ j,
      (mag (residual k (g X) (productBit k (g X) j) (X j))).natAbs ≤ b) := by
    funext X
    exact decide_eq_decide.mpr Iff.rfl
  rw [ht]
  apply h.budget
  simp only [testCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,residueCost,scaleCost,
    adder,Disclosure.Selective.Counts.high_width k hk]
  exact Nat.mul_le_mul_right _ he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
