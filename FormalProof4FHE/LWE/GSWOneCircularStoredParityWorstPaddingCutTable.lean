import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCoverFamily

/-! # Local evaluation of the circuit on all cut translations at once -/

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

/-- The table records possible values by class of label. -/
structure CutTable (l : ℕ) where
  wire : System k → Bool
  tag : Secret k → Fin l
  entry : Fin l × Bool → System k → Bool
  valid : ∀ t X, entry (tag t, wire (labelInput k t X)) X = true

variable {l : ℕ}

def matchesTags (a b : CutTable k l) (τ : Secret k → Fin l) (op : Bool → Bool → Bool)
    (c p q : Fin l × Bool) :=
  op p.2 q.2 = c.2 ∧ ∃ t, τ t = c.1 ∧ a.tag t = p.1 ∧ b.tag t = q.1

noncomputable def combineTable (a b : CutTable k l) (τ : Secret k → Fin l)
    (op : Bool → Bool → Bool) : CutTable k l where
  wire := fun X ↦ op (a.wire X) (b.wire X)
  tag := τ
  entry := fun c X ↦ decide (∃ z : (Fin l × Bool) × (Fin l × Bool),
    matchesTags k a b τ op c z.1 z.2 ∧ a.entry z.1 X = true ∧ b.entry z.2 X = true)
  valid := by
    intro t X
    exact decide_eq_true ⟨((a.tag t,a.wire (labelInput k t X)),(b.tag t,b.wire (labelInput k t X))),
      ⟨rfl,t,rfl,rfl,rfl⟩,a.valid t X,b.valid t X⟩

def tableConstant (τ : Secret k → Fin l) (d : Bool) : CutTable k l where
  wire := fun _ ↦ d
  tag := τ
  entry := fun c _ ↦ decide (c.2 = d)
  valid := fun _ _ ↦ by simp

def possibleCut (a : CutTable k l) (X : System k) :=
  decide (∃ i, a.entry (i,true) X = true)

theorem table_cover (a : CutTable k l) : coversCuts k a.wire (possibleCut k a) := by
  intro X t ht
  have hh := a.valid t X
  rw [ht] at hh
  exact decide_eq_true ⟨a.tag t,hh⟩

/-- A circuit with tables, preserving fan-out through series composition. -/
inductive TableSteps (l : ℕ) : Set (CutTable k l) → Set (CutTable k l) → ℕ → Prop
  | wires {A B₁} (h : B₁ ⊆ A) : TableSteps l A B₁ 0
  | constant (A) (τ : Secret k → Fin l) (d : Bool) :
      TableSteps l A {tableConstant k τ d} 0
  | gate {A} {a b : CutTable k l} (ha : a ∈ A) (hb : b ∈ A) (τ : Secret k → Fin l)
      (op : Bool → Bool → Bool) : TableSteps l A {combineTable k a b τ op} 1
  | parallel {A B₁ B₂ m n} : TableSteps l A B₁ m → TableSteps l A B₂ n →
      TableSteps l A (B₁ ∪ B₂) (m+n)
  | series {A B₁ B₂ m n} : TableSteps l A B₁ m → TableSteps l B₁ B₂ n →
      TableSteps l A B₂ (m+n)
  | budget {A B₁ m n} : TableSteps l A B₁ m → m ≤ n → TableSteps l A B₁ n

theorem table_lift (τ : Secret k → Fin l) {U U' : Signals (System k)}
    (h : Builds U U' m) (A : Set (CutTable k l)) (ha : U ⊆ CutTable.wire '' A) :
    ∃ A', TableSteps k l A A' m ∧ U' ⊆ CutTable.wire '' A' := by
  induction h generalizing A with
  | wires h => exact ⟨A,.wires (Set.Subset.refl _),h.trans ha⟩
  | constant _ d => exact ⟨_,.constant A τ d,Set.singleton_subset_iff.mpr ⟨_,rfl,rfl⟩⟩
  | gate hv hw op =>
    obtain ⟨a,h₁,rfl⟩ := ha hv
    obtain ⟨b,h₂,rfl⟩ := ha hw
    exact ⟨_,.gate h₁ h₂ τ op,Set.singleton_subset_iff.mpr ⟨_,rfl,rfl⟩⟩
  | parallel _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,hx⟩ := ih₁ A ha
    obtain ⟨_,h₂,hy⟩ := ih₂ A ha
    exact ⟨_,.parallel h₁ h₂,by rw [Set.image_union]; exact Set.union_subset_union hx hy⟩
  | series _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁,hx⟩ := ih₁ A ha
    obtain ⟨_,h₂,hy⟩ := ih₂ _ hx
    exact ⟨_,.series h₁ h₂,hy⟩
  | budget _ hn ih =>
    obtain ⟨_,h₁,hx⟩ := ih A ha
    exact ⟨_,.budget h₁ hn,hx⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
