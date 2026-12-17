import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableCompile

/-! # Exact initial tables from the actual translated mask and body wires -/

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

variable {l : ℕ}

noncomputable def fiberTable (a : System k → Bool) (τ : Secret k → Fin l) : CutTable k l where
  wire := a
  tag := τ
  entry := fun p X ↦ decide (∃ t, τ t = p.1 ∧ a (labelInput k t X) = p.2)
  valid := fun t _ ↦ decide_eq_true ⟨t,rfl,rfl⟩

def commonShift (d : Bool) := shiftRows k (fun _ _ ↦ d)

theorem wire_choice (a : System k → Bool) (ha : a ∈ systemWires k) :
    ∃ d : Secret k → Bool, ∀ t X, a (labelInput k t X) = a (commonShift k (d t) X) := by
  rcases ha with hm|hb
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨i,_,rfl⟩ := Set.mem_iUnion.mp hj
    exact ⟨fun _ ↦ false,fun _ _ ↦ rfl⟩
  obtain ⟨j,_,rfl⟩ := Set.mem_iUnion.mp hb
  exact ⟨fun t ↦ cutBits k t j,fun _ _ ↦ rfl⟩

noncomputable def entryCost : Polynomial ℕ := 2*(scheduleCost 0+1+1)


private theorem choose_gate {α ι : Type} [Fintype ι] {U : Signals α}
    (a : Bool → α → Bool) (d : ι → Bool) (τ : ι → Fin l) (p : Fin l × Bool)
    (ha : ∀ z, Builds U {a z} m) :
    Builds U {fun X ↦ decide (∃ t, τ t = p.1 ∧ a (d t) X = p.2)} (2*(m+1+1)) := by
  let P := fun (z : Bool) (X : α) ↦ (∃ t, τ t = p.1 ∧ d t = z) ∧ a z X = p.2
  have h (z : Bool) : Builds U {fun X ↦ decide (P z X)} (m+1) := by
    by_cases hh : ∃ t, τ t = p.1 ∧ d t = z
    · have he : (fun X ↦ decide (P z X)) = fun X ↦ decide (a z X = p.2) := by
        funext X
        simp [P,hh]
      rw [he]
      exact (ha z).series (.gate (Set.mem_singleton _) (Set.mem_singleton _) (fun x _ ↦ decide (x = p.2)))
    simpa [P,hh] using (Builds.constant U false).budget (Nat.zero_le (m+1))
  have he : (fun X ↦ decide (∃ t, τ t = p.1 ∧ a (d t) X = p.2)) =
      fun X ↦ decide (∃ z, P z X) := by
    funext X
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,P]
    exact ⟨fun ⟨t,ht,hu⟩ ↦ ⟨d t,⟨t,ht,rfl⟩,hu⟩,fun ⟨_,⟨t,ht,rfl⟩,hu⟩ ↦ ⟨t,ht,hu⟩⟩
  rw [he]
  have ht := table_or P h
  rw [Fintype.card_bool] at ht
  refine ht.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ?_))
  apply Set.mem_singleton_iff.mpr
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

theorem wire_ready (hk : 1 ≤ k) (a : System k → Bool) (ha : a ∈ systemWires k)
    (τ : Secret k → Fin l) :
    tableReady k (systemWires k) (fiberTable k a τ) (entryCost.eval k) := by
  obtain ⟨d,hd⟩ := wire_choice k a ha
  intro p
  let V₁ := fun z ↦ a ∘ commonShift k z
  have h (z : Bool) : Builds (systemWires k) {V₁ z} ((scheduleCost 0).eval k) := by
    let L : Schedule k := fun _ _ ↦ z
    have hl : scheduleReady k L ((0 : Polynomial ℕ).eval k) :=
      fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _)
    have hw : V₁ z ∈ pull (shiftRows k L) (systemWires k) := ⟨a,ha,rfl⟩
    exact (schedule_gates k hk L 0 hl).series (n := 0) (.wires (Set.singleton_subset_iff.mpr hw))
  have he : (fiberTable k a τ).entry p = fun X ↦ decide (∃ t, τ t = p.1 ∧ V₁ (d t) X = p.2) := by
    funext X
    apply Bool.eq_iff_iff.mpr
    simp only [fiberTable,decide_eq_true_eq,hd,V₁,Function.comp_apply]
  rw [he,entryCost,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_add,Polynomial.eval_one]
  exact choose_gate V₁ d τ p h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
