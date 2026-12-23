import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCenters

/-! # Binary LWE protects genuine cut labels incident to publicly selected vertices -/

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

variable {z : ℕ}

def menuReady (q : System k → Fin z) (b : ℕ) :=
  (∀ X Y₁, sameResidues k X Y₁ → q X = q Y₁) ∧
    ∀ d, Builds (systemWires k) {fun X ↦ decide (d = q X)} b

noncomputable def menuRule (q : System k → Fin z) (U : Fin z → Centers k m) : Rule k :=
  fun s X ↦ incidentLabel k (U (q X)) s

noncomputable def menuBranch (q : System k → Fin z) (U : Fin z → Centers k m)
    (d : Fin z × (Fin m → Bool)) : CutBranch k where
  mask := centerMask k (U d.1)
  value := fillCenters k (U d.1) d.2
  guard X := decide (d.1 = q X)
  pivot := centerPivot k (U d.1)
  label _ := centerBit k (U d.1) d.2

theorem menu_represented (q : System k → Fin z) (U : Fin z → Centers k m)
    (b l : ℕ) (hq : menuReady k q b) (hc : z*2^m ≤ l) :
    represented k (menuRule k q U) b l := by
  apply represented_by_choice k _ (menuBranch k q U) b l _ _
    (fun s X ↦ (q X,s ∘ U (q X)))
  · intro s X d
    simp only [CutBranch.active,menuBranch,decide_eq_true_eq,center_face,
      Prod.ext_iff]
    exact ⟨fun ⟨ht,hd⟩ ↦ ⟨hd,by rw [← hd]; exact ht⟩,
      fun ⟨hd,ht⟩ ↦ ⟨by rw [hd]; exact ht,hd⟩⟩
  · intro s X
    funext j
    exact incident_exact k (U (q X)) s j
  · simpa using hc
  · intro d
    refine ⟨?_,fun _ _ _ ↦ rfl,hq.2 d.1,?_⟩
    · intro X Y₁ h
      simp only [menuBranch,hq.1 X Y₁ h]
    intro j
    exact (Builds.constant _ (centerBit k (U d.1) d.2 j)).budget (Nat.zero_le _)

theorem menu_secure (hl : Hard dimension) (P L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (z m : ℕ) (q : System i → Fin z)
        (U : Fin z → Centers i m) (F : System i → Bool),
        menuReady i q (P.eval i) → z * 2^m ≤ L.eval i →
        Builds (systemWires i) {F} (J.eval i) →
        |ruleMean i hk r (menuRule i q U) F - uniformMean i F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := expansion_secure hl P L J
  exact ⟨ε,hε,fun i hk r _ _ q U F hq hc hf ↦
    h i hk r _ F (menu_represented i q U _ _ hq hc) hf⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
