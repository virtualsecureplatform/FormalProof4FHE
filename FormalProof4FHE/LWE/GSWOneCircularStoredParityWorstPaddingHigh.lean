import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSolver
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSingleFamily

/-! # High digits suffice for every approximate hint -/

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

def raiseBatch (X : auxB) : Batch k := (upMask k X.1,upWord k ∘ X.2)

theorem rounding_signal (s : Secret k) (j : Fin M) :
    (LatticeCrypto.centeredRepr (signal s j - upWord k (reducedSignal k s j))).natAbs ≤ B := by
  have he := digit_small k (GSWMixedStoredView.weight (native k) N r₀ j)
  have hz : (LatticeCrypto.centeredRepr (0:R)).natAbs ≤ B := by
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le B)
  simp only [StoredParity.signal,reducedSignal,GSWBinaryRandomization.signal,Function.comp_apply]
  cases h : shape (native k) N r₀ j <;>
    simp only [GSWBinaryRandomization.monomialValue,binaryEmbed] <;>
    (try split_ifs) <;> simp only [mul_zero,mul_one,map_zero,sub_self] <;> assumption

def valid (s : Secret k) (H : auxB) (b : ℕ) :=
  ∀ j, (LatticeCrypto.centeredRepr
    (H.2 j - ((binaryEmbed s ᵥ* H.1) j + reducedSignal k s j))).natAbs ≤ b

theorem raise_valid (s : Secret k) (H : auxB) (b : ℕ) (h : valid k s H b) :
    Small k ((b+1)*B) ((raiseBatch k H).2 -
      (binaryEmbed s ᵥ* (raiseBatch k H).1 + signal s)) := by
  intro j
  simp only [raiseBatch,Pi.sub_apply,Pi.add_apply,Function.comp_apply]
  have he := (centeredRepr_sub_natAbs_le
    (upWord k (H.2 j - ((binaryEmbed s ᵥ* H.1) j + reducedSignal k s j)))
    (signal s j - upWord k (reducedSignal k s j))).trans
      (Nat.add_le_add ((up_norm k _).le.trans (Nat.mul_le_mul_left B (h j))) (rounding_signal k s j))
  rw [map_sub,map_add,up_product] at he
  rw [Nat.succ_mul,mul_comm b]
  convert he using 3
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
