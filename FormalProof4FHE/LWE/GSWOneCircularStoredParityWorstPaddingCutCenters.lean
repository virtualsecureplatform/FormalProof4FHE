import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRepresented

/-! # Keeping both secret endpoints on all edges touching a selected set -/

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

abbrev Centers (m : ℕ) := Fin m ↪ Fin N

def touches (u : Centers k m) (j : Edge k) :=
  j.val.1 ∈ Set.range u ∨ j.val.2 ∈ Set.range u

noncomputable def centerMask (u : Centers k m) : Secret k :=
  fun i ↦ decide (i ∈ Set.range u)

noncomputable def fillCenters (u : Centers k m) (t : Fin m → Bool) : Secret k :=
  Function.extend u t (fun _ ↦ false)

theorem center_face (u : Centers k m) (s : Secret k) (t : Fin m → Bool) :
    face k (centerMask k u) (fillCenters k u t) s ↔ t = s ∘ u := by
  simp only [face,Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.keep,
    centerMask,fillCenters,funext_iff]
  constructor
  · intro h i
    simpa [Set.mem_range_self,u.injective.extend_apply] using (h (u i)).symm
  intro h i
  by_cases he : i ∈ Set.range u
  · obtain ⟨j,rfl⟩ := he
    rw [u.injective.extend_apply,h j]
    rfl
  simp [he]

noncomputable def centerPivot (u : Centers k m) : Pivot k :=
  fun j ↦ if j.val.1 ∈ Set.range u then j.val.2 else j.val.1

noncomputable def centerBit (u : Centers k m) (t : Fin m → Bool) (j : Edge k) :=
  if j.val.1 ∈ Set.range u then fillCenters k u t j.val.1 else fillCenters k u t j.val.2

noncomputable def incidentLabel (u : Centers k m) (s : Secret k) (j : Edge k) :=
  if touches k u j then cutBits k s j else s j.val.1

theorem incident_exact (u : Centers k m) (s : Secret k) (j : Edge k) :
    xor (s (centerPivot k u j)) (centerBit k u (s ∘ u) j) = incidentLabel k u s j := by
  have hh (i) (hi' : i ∈ Set.range u) : fillCenters k u (s ∘ u) i = s i := by
    obtain ⟨l,rfl⟩ := hi'
    exact u.injective.extend_apply _ _ _
  by_cases ha : j.val.1 ∈ Set.range u
  · simp only [centerPivot,centerBit,incidentLabel,touches,ha,true_or,ite_true,hh _ ha,cutBits]
    exact Bool.xor_comm _ _
  by_cases hb : j.val.2 ∈ Set.range u
  · simp [centerPivot,centerBit,incidentLabel,touches,ha,hb,hh _ hb,cutBits]
  simp [centerPivot,centerBit,incidentLabel,touches,ha,hb,fillCenters,
    Function.extend_apply' _ _ _ (show ¬ ∃ i, u i = j.val.2 from hb)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
