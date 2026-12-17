import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableGate

/-! # Compiling shared table circuits without unfolding shared gates -/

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

variable {l c : ℕ}

theorem ready_mono {U U' : Signals (System k)} (hu : U ⊆ U') {a : CutTable k l}
    (ha : tableReady k U a c) : tableReady k U' a c := by
  intro p
  simpa using (Builds.wires hu).series (ha p)

theorem compile_steps {A A' : Set (CutTable k l)} (h : TableSteps k l A A' m)
    (U : Signals (System k)) (hu : ∀ a ∈ A, tableReady k U a c) :
    ∃ U', Builds U U' (m * tableStepCost l c) ∧ ∀ a ∈ A', tableReady k U' a c := by
  induction h generalizing U with
  | wires h =>
    rw [zero_mul]
    exact ⟨U,.wires (Set.Subset.refl _),fun a ha ↦ hu a (h ha)⟩
  | constant A τ d =>
    rw [zero_mul]
    refine ⟨U,.wires (Set.Subset.refl _),?_⟩
    rintro _ rfl p
    exact (Builds.constant _ _).budget (Nat.zero_le c)
  | gate ha hb τ op =>
    rw [one_mul]
    refine ⟨_,table_gate k U _ _ (hu _ ha) (hu _ hb) τ op,?_⟩
    rintro _ rfl p
    exact (Builds.wires (Set.singleton_subset_iff.mpr (Set.mem_range_self p))).budget (Nat.zero_le c)
  | parallel _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,hx⟩ := ih₁ U hu
    obtain ⟨_,h₂,hy⟩ := ih₂ U hu
    rw [Nat.add_mul]
    refine ⟨_,h₁.parallel h₂,?_⟩
    rintro a (ha|ha)
    · exact ready_mono k Set.subset_union_left (hx _ ha)
    exact ready_mono k Set.subset_union_right (hy _ ha)
  | series _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,hx⟩ := ih₁ U hu
    obtain ⟨_,h₂,hy⟩ := ih₂ _ hx
    rw [Nat.add_mul]
    exact ⟨_,h₁.series h₂,hy⟩
  | budget _ hn ih =>
    obtain ⟨_,h₁,hx⟩ := ih U hu
    exact ⟨_,h₁.budget (Nat.mul_le_mul_right _ hn),hx⟩

def tableRun (F : System k → Bool) (a : CutTable k l) (c m : ℕ) :=
  a.wire = F ∧ ∃ A A', TableSteps k l A A' m ∧ a ∈ A' ∧
    ∀ d ∈ A, tableReady k (systemWires k) d c

theorem run_gates (F : System k → Bool) (a : CutTable k l) (h : tableRun k F a c m) :
    Builds (systemWires k) {possibleCut k a} (m * tableStepCost l c + l*(c+1)) := by
  obtain ⟨_,_,_,hs,ha,hr⟩ := h
  obtain ⟨U,hU,hx⟩ := compile_steps k hs _ hr
  exact hU.series (possible_gate k U a (hx _ ha))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
