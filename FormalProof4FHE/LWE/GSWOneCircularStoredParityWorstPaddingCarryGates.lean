import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitUniform
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryImage

/-! # Boolean costs for adaptive modular multiplication and rounding -/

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
local notation "ww" => (w+w)

theorem product_bits (x y : T) :
    x*y = ∑ i : Fin ww, if (word ww x).getLsbD i.val then (2:T)^i.val * y else 0 := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have he := PublicRelation.Lifted.DigitResponse.expand_bits ww x.val (hq ▸ x.val_lt)
  have ht := congrArg (Nat.cast : ℕ → T) he
  rw [ZMod.natCast_zmod_val,Nat.cast_sum] at ht
  conv_lhs => rw [← ht,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,Bool.true_and]
  split <;> simp

def multiplyCost (l a b : ℕ) := l*(l*(a+(b+scaleCost l)+1)+adder l)

theorem multiply_gates (f g : Batch k → T) (a b : ℕ)
    (hf : Has raw ww f a) (hg : Has raw ww g b) :
    Has raw ww (fun x ↦ f x * g x) (multiplyCost ww a b) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hh (i : Fin ww) : Builds raw {fun x ↦ (word ww (f x)).getLsbD i.val} a := by
    exact (hf.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ⟨i,rfl⟩))).budget (by omega)
  have ht (i : Fin ww) := IntervalCover.Circuit.Gates.Validation.select (hh i)
    (times hq hg ((2:T)^i.val))
  simp only [product_bits k (f _) (g _)]
  simpa only [Finset.card_univ,Fintype.card_fin,multiplyCost,scaleCost] using!
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ ht Finset.univ

theorem nearest_gates (hk : 1 ≤ k) (f : Batch k → T) (a : ℕ) (hf : Has raw ww f a) :
    Eigen.Bit raw (fun x ↦ parityHom k hk (nearestDigit k (f x))) (a+adder ww) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hw : 0 < w := by rw [Disclosure.Selective.Counts.high_width k hk]; unfold scale; omega
  simp only [Eigen.Bit,nearestDigit,high_bit k hk]
  have hu := plus hq hf (constant (↑(D/2 : ℕ) : T))
  exact (hu.series (n := 0) (.wires (Set.singleton_subset_iff.mpr
    ⟨⟨w,by omega⟩,rfl⟩))).budget (by omega)

def rowCost (n l a b : ℕ) :=
  b + (n * (multiplyCost l a b + adder l) + scaleCost l) + adder l

theorem row_gates (c z : Batch k → Edge k → T) (y : Batch k → T) (a b : ℕ)
    (hc : ∀ j, Has raw ww (fun X ↦ c X j) a)
    (hz : ∀ j, Has raw ww (fun X ↦ z X j) b) (hy : Has raw ww y b) :
    Has raw ww (fun X ↦ mixRow k (c X) (z X) (y X)) (rowCost E₀ ww a b) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hh := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun j ↦ multiply_gates k _ _ a b (hc j) (hz j)) Finset.univ
  rw [Finset.card_univ] at hh
  simp only [mixRow,sub_eq_add_neg]
  exact plus hq hy (negate hq hh)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
