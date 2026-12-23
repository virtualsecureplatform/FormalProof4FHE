import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingNativeFamily

/-! # Native sample reduction preserves the carry of the inner product -/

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

theorem double_dvd (hk : 3 ≤ k) : D * D ∣ modulus k := by
  rw [Disclosure.Selective.Counts.radix_size k (by omega),← pow_add]
  unfold modulus
  apply pow_dvd_pow
  rw [pow_two]
  have ht : 4 ≤ scale k := by unfold scale; omega
  nlinarith

def trim (hk : 3 ≤ k) := ZMod.castHom (double_dvd k hk) T

theorem trim_norm (hk : 3 ≤ k) (x : R) : (mag (trim k hk x)).natAbs ≤ (mag x).natAbs := by
  have h : ((mag x : ℤ) : T) = trim k hk x := by
    rw [← map_intCast (trim k hk),LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  rw [← h]
  exact centeredRepr_intCast_natAbs_le _

def sampleEq (hk : 3 ≤ k) (X : Batch k) (j : Fin M) : Equation k :=
  (fun i ↦ trim k hk (X.1 i j),trim k hk (X.2 j))

theorem sample_phase (hk : 3 ≤ k) (s : Secret k) (A : Pad k) (e : Body k) (j : Fin M) :
    let y := sampleEq k hk (A,binaryEmbed s ᵥ* A + e) j
    y.2 = dotProduct (binaryEmbed s) y.1 + trim k hk (e j) := by
  simp only [sampleEq,Pi.add_apply,map_add,vecMul,dotProduct,map_sum,map_mul,binaryEmbed]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem sample_shift (hk : 3 ≤ k) (s : Secret k) (A : Pad k) (e : Body k)
    (j : Fin M) (v : Z) (r : Equation k) :
    residual k s v (sampleEq k hk (A,binaryEmbed s ᵥ* A + e) j + r) =
      trim k hk (e j) + residual k s v r := by
  simp only [residual,Prod.fst_add,Prod.snd_add,dotProduct_add]
  rw [sample_phase]
  abel

def translated (hk : 3 ≤ k) (slot : Edge k → Fin M) (X : Batch k) (U : System k) :
    System k := fun t ↦ sampleEq k hk X (slot t) + U t

def trueShift (s : Secret k) : System k :=
  fun t ↦ (0,embedDigit k (productBit k s t))

theorem shifted_exact (hk : 3 ≤ k) (slot : Edge k → Fin M)
    (s : Secret k) (A : Pad k) (e : Body k) (t : Edge k) :
    residual k s (productBit k s t)
      (translated k hk slot (A,binaryEmbed s ᵥ* A + e) (trueShift k s) t) =
        trim k hk (e (slot t)) := by
  rw [translated,sample_shift]
  simp [trueShift,residual]

theorem shifted_bound (hk : 3 ≤ k) (slot : Edge k → Fin M)
    (s : Secret k) (A : Pad k) (e : Body k) (U : System k) (b : ℕ)
    (he : ∀ j, (mag (e j)).natAbs ≤ narrowPrecision k) (hu : consistent k s U b) :
    consistent k s (translated k hk slot (A,binaryEmbed s ᵥ* A + e) U)
      (narrowPrecision k + b) := by
  intro t
  rw [translated,sample_shift]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
    ((trim_norm k hk _).trans (he _)) (hu t))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
