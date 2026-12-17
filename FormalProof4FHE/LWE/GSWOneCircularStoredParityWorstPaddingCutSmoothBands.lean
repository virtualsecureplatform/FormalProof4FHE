import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothMenu

/-! # Moving the internal product coefficient through two intervals -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

def internalMove (S : Finset (Fin N)) (u : T) : Displacement k :=
  fun s _ j ↦ if j.val.1 ∈ S ∧ j.val.2 ∈ S ∧ s j.val.1 ∧ s j.val.2 then u else 0

def amplitudeRows (S : Finset (Fin N)) (A : Coefficients k) (s : Secret k)
    (e : NoiseT) (u : T) :=
  omitInternal k S A s (internalMove k S u s A + e)

theorem unit_coefficient (hk : 1 ≤ k) : embedDigit k 1 = (D:T) := by
  have hn : 1 < D := by
    rw [Disclosure.Selective.Counts.radix_size k hk]
    exact one_lt_pow₀ (by decide) (by unfold scale; omega)
  have : Fact (1 < D) := ⟨hn⟩
  change (↑(D * (1 : Z).val) : T) = _
  rw [ZMod.val_one,mul_one]

theorem amplitude_restore (hk : 1 ≤ k) (S : Finset (Fin N)) (A : Coefficients k)
    (s : Secret k) (e : NoiseT) (u : T) :
    amplitudeRows k S A s e (D+u) =
      equations k A s (internalMove k S u s A + e) := by
  funext j
  by_cases h : j.val.1 ∈ S ∧ j.val.2 ∈ S
  · obtain ⟨ha,hb⟩ := h
    cases hx : s j.val.1 <;> cases hy : s j.val.2 <;>
      simp [amplitudeRows,omitInternal,labelledRows,internalMove,equations,
        productBit,binaryEmbed,ha,hb,hx,hy,unit_coefficient k hk,add_assoc]
  have ht : ¬(j.val.1 ∈ S ∧ j.val.2 ∈ S ∧ s j.val.1 ∧ s j.val.2) :=
    fun hh ↦ h ⟨hh.1,hh.2.1⟩
  simp only [amplitudeRows,omitInternal,labelledRows,internalMove,equations,
    Pi.add_apply,ite_eq_right h,ite_eq_right ht]

def band (b : ℕ) (i : Fin (2*b+1)) : T := UniformInterval.value (D*D) b i

theorem band_small (S : Finset (Fin N)) (b : ℕ) (i : Fin (2*b+1)) :
    smallMove k b (internalMove k S (band k b i)) := by
  intro s A j
  unfold internalMove
  split
  · exact UniformInterval.value_centered_bound _ _ _
  simp [LatticeCrypto.centeredRepr_eq_valMinAbs]

def twoBands (b : ℕ) (S : Finset (Fin N)) (f : System k → Secret k)
    (s : Secret k) (A : Coefficients k) (e : NoiseT) :=
  ∀ i : Fin (2*b+1),
    f (amplitudeRows k S A s e (D + band k b i)) = s ∧
    nearHalf k S s (f (amplitudeRows k S A s e (band k b i)))

theorem two_bands_of_change (hk : 1 ≤ k) (b : ℕ) (S : Finset (Fin N))
    (f : System k → Secret k) (s : Secret k) (A : Coefficients k) (e : NoiseT)
    (h : sharpChange k b f (fun _ ↦ S) (fun _ ↦ f)
      (fun i ↦ internalMove k S (band k b i)) s A e) :
    twoBands k b S f s A e := by
  intro i
  rw [amplitude_restore k hk]
  exact ⟨h.1 _ (band_small k S b i s A),h.2 i⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
