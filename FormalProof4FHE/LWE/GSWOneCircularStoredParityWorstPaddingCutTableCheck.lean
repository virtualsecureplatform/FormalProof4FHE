import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableBits

/-! # Propagating local compatibility through an entire shared circuit -/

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

variable {l n : ℕ}

def checkedSteps (Ω : Set (System k)) (A A' : Set (CutTable k l)) (d : ℕ) :=
  TableSteps k l A A' d ∧ ∀ X ∈ Ω, (∀ a ∈ A, tableExact k X a) →
    ∀ a ∈ A', tableExact k X a

variable (Ω : Set (System k)) {A A' A'' : Set (CutTable k l)}

theorem check_wires (h : A' ⊆ A) : checkedSteps k Ω A A' 0 :=
  ⟨.wires h,fun _ _ ha a hx ↦ ha a (h hx)⟩

theorem check_constant (τ : Secret k → Fin l) (d : Bool) :
    checkedSteps k Ω A {tableConstant k τ d} 0 := by
  refine ⟨.constant A τ d,?_⟩
  rintro X _ _ _ rfl
  exact constant_exact k X τ d

theorem check_join {a b : CutTable k l} (ha : a ∈ A) (hb : b ∈ A)
    (τ : Secret k → Fin l) (op : Bool → Bool → Bool)
    (hj : ∀ X ∈ Ω, joinsAt k X a b τ op) :
    checkedSteps k Ω A {combineTable k a b τ op} 1 := by
  refine ⟨.gate ha hb τ op,?_⟩
  rintro X hx h _ rfl
  exact joined_exact k X a b τ op (h a ha) (h b hb) (hj X hx)

theorem check_parallel (h : checkedSteps k Ω A A' m) (h' : checkedSteps k Ω A A'' n) :
    checkedSteps k Ω A (A' ∪ A'') (m+n) := by
  refine ⟨.parallel h.1 h'.1,?_⟩
  rintro X hx ha a (h₁|h₂)
  · exact h.2 X hx ha a h₁
  exact h'.2 X hx ha a h₂

theorem check_series (h : checkedSteps k Ω A A' m) (h' : checkedSteps k Ω A' A'' n) :
    checkedSteps k Ω A A'' (m+n) :=
  ⟨.series h.1 h'.1,fun X hx ha ↦ h'.2 X hx (h.2 X hx ha)⟩

theorem check_budget (h : checkedSteps k Ω A A' m) (hn : m ≤ n) :
    checkedSteps k Ω A A' n := ⟨.budget h.1 hn,h.2⟩

def checkedRun (F : System k → Bool) (l n : ℕ) :=
  ∃ A, checkedSteps k Ω (tableInputs k l) A n ∧ ∃ a ∈ A, a.wire = F

noncomputable def uniformMass (Ω : Set (System k)) := 𝔼 X, if X ∈ Ω then (1:ℝ) else 0

theorem check_rejection (F : System k → Bool) (h : checkedRun k Ω F l m) :
    ∃ a : CutTable k l, evaluated k F a m ∧
      uniformMass k Ω ≤ 1 - uniformMean k (possibleCut k a) + uniformMean k (hasCut k F) := by
  obtain ⟨A,hs,a,ha,rfl⟩ := h
  refine ⟨a,⟨rfl,A,hs.1,ha⟩,?_⟩
  unfold uniformMass uniformMean
  conv_rhs => lhs; lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := System k)) (1:ℝ)]
  rw [← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro X _
  split
  · rename_i hx
    rw [possible_exact k X a (hs.2 X hx (initial_exact k X) a ha)]
    simp
  cases possibleCut k a X <;> cases hasCut k a.wire X <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
