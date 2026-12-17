import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFragment

/-! # Rare partial agreement at polynomial noise -/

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

def fragmentSize := 4*(k+1)^4

theorem fragment_rare :
    ∀ᶠ i in atTop, uniformMass i {X | fragment i (narrowPrecision i) (fragmentSize i) X}
      ≤ 1/(2:ℝ)^dimension i := by
  filter_upwards [eventually_polynomial_lt ((4*(Polynomial.X+1)^4+2)*(size*size+1)),
    eventually_ge_atTop 1] with i hp hk
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,size_eq] at hp
  let a := dimension i * dimension i + 1
  have hd : (4*narrowPrecision i+2)*(2^(i+1)*a) ≤ radixSize i := by
    rw [mul_left_comm,Disclosure.Selective.Counts.radix_size i hk]
    change _ ≤ 2^(2*(i+1))
    rw [two_mul,pow_add 2 (i+1) (i+1)]
    exact Nat.mul_le_mul_left (2^(i+1)) (hp.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)))
  have hu := fragment_mass i _ _ (fragmentSize i) hd
  have he : (i+1)*fragmentSize i = dimension i + dimension i := by
    change (i+1)*(4*(i+1)^4) = 2*(i+1)^5*1 + 2*(i+1)^5*1
    ring
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,he,pow_add (2:ℝ) (dimension i) (dimension i)] at hu
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^dimension i * (a:ℝ)^fragmentSize i by
    unfold a; positivity)
  rw [one_mul, mul_assoc, ← mul_assoc ((2:ℝ)^dimension i)]
  simpa only [a,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
