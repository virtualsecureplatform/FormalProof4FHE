import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleGates

/-! # The low mask projection of uniform equations is exactly uniform -/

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

abbrev Coefficients := Edge k → Fin N → T

def restrictMasks (p : Picks k) : Coefficients k →+ (hi) where
  toFun C j i := lower k (C (p j) i)
  map_zero' := by funext j i; exact map_zero (lower k)
  map_add' C E := by funext j i; exact map_add (lower k) _ _

theorem restrict_onto (p : Picks k) : Function.Surjective (restrictMasks k p) := by
  intro A
  let F := fun j i ↦ ((A j i).val : T)
  refine ⟨Function.extend p F 0,?_⟩
  funext j i
  change lower k (Function.extend p F 0 (p j) i) = _
  rw [p.injective.extend_apply]
  simp only [F,map_natCast,ZMod.natCast_zmod_val]

theorem restrict_uniform (p : Picks k) (F : (hi) → ℝ) :
    (𝔼 C : Coefficients k, F (restrictMasks k p C)) = 𝔼 A, F A := by
  let r := restrictMasks k p
  have h (A : hi) : (𝔼 C, F (r C)) = 𝔼 C, F (r C + A) := by
    obtain ⟨E,rfl⟩ := restrict_onto k p A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add r C E).symm
  calc
    _ = 𝔼 A : hi, 𝔼 C, F (r C + A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : Coefficients k) : (𝔼 A, F (r C + A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (r C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

def equations (C : Coefficients k) (s : Secret k) (e : Edge k → T) : System k :=
  fun t ↦ (C t, dotProduct (binaryEmbed s) (C t) + embedDigit k (productBit k s t) + e t)

def decodes (g : System k → Secret k) (b : ℕ) (C : Coefficients k) :=
  ∀ (s : Secret k) (e : Edge k → T), (∀ t, (mag (e t)).natAbs ≤ b) → g (equations k C s e) = s

noncomputable def equationRisk (g : System k → Secret k) (b : ℕ) :=
  𝔼 C : Coefficients k, if decodes k g b C then (0:ℝ) else 1

theorem equation_bound (g : System k → Secret k) (p : Picks k) (b : ℕ) :
    equationRisk k g b ≤ systemRisk k g p b := by
  unfold systemRisk
  rw [← restrict_uniform k p]
  apply Finset.expect_le_expect
  intro C _
  by_cases h : universalAt k g p b (restrictMasks k p C)
  · have hd : decodes k g b C := by
      intro s e he
      apply h _ rfl s
      intro t
      simpa only [equations,residual,add_sub_cancel_left] using he t
    rw [ite_eq_left h,ite_eq_left hd]
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
