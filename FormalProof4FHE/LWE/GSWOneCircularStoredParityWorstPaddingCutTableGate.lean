import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTable

/-! # Circuit bounds for joining tables of possible values -/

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
open Hint.Gram.Moment.Divisor.Row.Fixed (disjoin)

theorem table_or {α ι : Type} [Fintype ι] {U : Signals α} (p : ι → α → Prop)
    [∀ i X, Decidable (p i X)] (h : ∀ i, Builds U {fun X ↦ decide (p i X)} c) :
    Builds U {fun X ↦ decide (∃ i, p i X)} (Fintype.card ι * (c+1)) := by
  simpa using disjoin p h Finset.univ

def tableReady (U : Signals (System k)) (a : CutTable k l) (n : ℕ) :=
  ∀ p, Builds U {a.entry p} n

theorem table_entry_gate (U : Signals (System k)) (a b : CutTable k l)
    (ha : tableReady k U a c) (hb : tableReady k U b c)
    (τ : Secret k → Fin l) (op : Bool → Bool → Bool) (d : Fin l × Bool) :
    Builds U {(combineTable k a b τ op).entry d}
      ((l*2*(l*2)) * (c+c+1+1)) := by
  let P := fun (z : (Fin l × Bool) × (Fin l × Bool)) X ↦
    matchesTags k a b τ op d z.1 z.2 ∧ a.entry z.1 X = true ∧ b.entry z.2 X = true
  have he (z : (Fin l × Bool) × (Fin l × Bool)) :
      Builds U {fun X ↦ decide (P z X)} (c+c+1) := by
    by_cases h : matchesTags k a b τ op d z.1 z.2
    · simpa [P,h] using combine (ha z.1) (hb z.2) (· && ·)
    simpa [P,h] using (Builds.constant U false).budget (Nat.zero_le (c+c+1))
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using! table_or P he

def tableStepCost (l c : ℕ) := l*2 * ((l*2*(l*2)) * (c+c+1+1))

theorem table_gate (U : Signals (System k)) (a b : CutTable k l)
    (ha : tableReady k U a c) (hb : tableReady k U b c)
    (τ : Secret k → Fin l) (op : Bool → Bool → Bool) :
    Builds U (Set.range (combineTable k a b τ op).entry) (tableStepCost l c) := by
  simpa only [tableStepCost,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
    bank _ (table_entry_gate k U a b ha hb τ op)

theorem possible_gate (U : Signals (System k)) (a : CutTable k l) (ha : tableReady k U a c) :
    Builds U {possibleCut k a} (l*(c+1)) := by
  have h (i : Fin l) : Builds U {fun X ↦ decide (a.entry (i,true) X = true)} c := by
    simpa using ha (i,true)
  have ht := table_or (fun i X ↦ a.entry (i,true) X = true) h
  rw [Fintype.card_fin] at ht
  refine ht.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ?_))
  apply Set.mem_singleton_iff.mpr
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [possibleCut,decide_eq_true_eq]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
