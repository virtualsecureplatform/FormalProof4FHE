import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingLowGates

/-! # A single public displacement on a masked product equation -/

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

def displace (j : Edge k) (X : System k) : System k :=
  fun i ↦ ((X i).1,(X i).2 + if i = j then embedDigit k 1 else 0)

theorem displaced (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k) (b : ℕ)
    (C : Coefficients k) (h : recognizes k F p b (restrictMasks k p C))
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) (j : Edge k) :
    F (equations k C s e) = true ∧ F (displace k j (equations k C s e)) = false := by
  refine ⟨(h C rfl s e he _).mpr rfl,?_⟩
  let v : Labels k := fun i ↦ productBit k s i + if i = j then 1 else 0
  have hv : v ≠ productBit k s := by
    intro hm
    have heq := congrArg (fun z : Labels k ↦ embedDigit k (z j)) hm
    simp only [v,ite_true,map_add,add_eq_left] at heq
    have ht := digit_separation k hk
    rw [heq,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min] at ht
    simp at ht
    exact NeZero.ne D ht.symm
  have hx : displace k j (equations k C s e) = labelled k C s e v := by
    funext i
    refine Prod.ext rfl ?_
    simp only [displace,equations,labelled,v,map_add]
    split
    · abel
    · simp
  rw [hx,Bool.eq_false_iff]
  exact fun ht ↦ hv ((h C rfl s e he v).mp ht)

noncomputable def recognitionRisk (F : System k → Bool) (p : Picks k) (b : ℕ) :=
  𝔼 A : hi, if recognizes k F p b A then (0:ℝ) else 1

theorem recognition_bound (g : System k → Secret k) (p : Picks k) (b : ℕ)
    (hb : 2*b < D) :
    recognitionRisk k (accepts k g b) p b ≤ systemRisk k g p b := by
  apply Finset.expect_le_expect
  intro A _
  by_cases h : universalAt k g p b A
  · rw [ite_eq_left h,ite_eq_left (recognizes_of_universal k g p b hb A h)]
  rw [ite_eq_right h]
  split <;> norm_num

theorem recognition_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ (F : System i → Bool) (p : Picks i),
        Builds (systemWires i) {F} (J.eval i) ∧ recognitionRisk i F p (Q.eval i) ≤ ε i := by
  obtain ⟨J,ε,hε,h⟩ := equations_of_failure hl hn
  refine ⟨testCost J,ε,hε,fun Q ↦ ?_⟩
  apply ((h Q).and_eventually ((separated_eventually Q).and (eventually_ge_atTop 1))).mono
  rintro i ⟨⟨g,hg,_,p,hr⟩,hs,hk⟩
  exact ⟨_,p,accepts_gates i hk g J hg _,(recognition_bound i g p _ hs).trans hr⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
