import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFalse

/-! # The signs on the two secrets with the same cut -/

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

theorem wave_complement (s u : Secret k) :
    cutWave k s u * cutWave k (fun j ↦ !s j) u = (-1:ℝ)^(modeDegree k u) := by
  rw [cutWave,cutWave,← pow_add]
  apply congrArg (fun n : ℕ ↦ (-1:ℝ)^n)
  simp only [Overlap.count,Query.overlap,← Finset.sum_add_distrib,modeDegree]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : s j <;> by_cases hx : u j <;> simp [hs,hx]

theorem wave_fiber (s t u : Secret k) (hu : Even (modeDegree k u))
    (ht : cutBits k t = cutBits k s) :
    cutWave k s u * cutWave k t u = 1 := by
  rcases (cut_fiber k s t).mp ht with rfl | rfl
  · rw [← sq,← sq_abs,wave_abs,one_pow]
  rw [wave_complement,hu.neg_one_pow]

theorem wave_centered (u : Secret k) (hu : 0 < modeDegree k u) :
    (𝔼 t, cutWave k t u) = 0 := by
  let z : Secret k := fun _ ↦ false
  have hn : u ≠ z := by
    intro he
    rw [he] at hu
    simp [modeDegree,z] at hu
  have hz (t : Secret k) : cutWave k t z = 1 := by
    simp [cutWave,Overlap.count,Query.overlap,z]
  simpa only [hz,mul_one,ite_eq_right hn] using wave_inner k u z

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
