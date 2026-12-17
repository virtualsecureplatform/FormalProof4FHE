import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstVerify

/-! # A single circuit merging every verified candidate on the original key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

open Correction.Affine.Digits.Feedback
open Correction.Affine.Rigidity.Public

variable {m : ℕ} (g : Fin m → Guess k)

def merge : Guess k := fun v j ↦ !(decide (∀ i, Point.gate k (g i) v j = false))

noncomputable def mergeSize (P L : Polynomial ℕ) :=
  L * (Point.budget P + 1 + 1) + 1

theorem merge_size (P L : Polynomial ℕ) (h : m = L.eval k)
    (hg : ∀ i, Fits k (g i) (P.eval k)) :
    Fits k (merge k g) ((mergeSize P L).eval k) := by
  intro j
  have hc (i) : Builds (wires k) {fun v ↦ decide (Point.gate k (g i) v j = false)}
      ((Point.budget P).eval k + 1) :=
    combine (Point.builds k P (g i) (hg i) j) (Builds.constant _ false)
      (fun x _ ↦ decide (x = false))
  have hu := IntervalCover.Circuit.Gates.Validation.every
    (fun i v ↦ Point.gate k (g i) v j = false) hc
  simp only [Fintype.card_fin,h] at hu
  simp only [mergeSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one]
  have ht := combine hu (Builds.constant _ false) (fun x _ ↦ !x)
  simp only [add_zero] at ht
  convert ht using 2
  funext v
  unfold merge
  congr 2

theorem merge_correct (x : Batch k) (hx : x ∈ support (fixedKey (fresh k) s))
    (hc : Rows.cost k (s,x) < 1) (i : Fin m) (hi : g i (save x) = s) :
    merge k g (save x) = s := by
  funext j
  unfold merge
  simp_rw [correct_gate k _ s x hx hc]
  cases hj : s j
  · have he (u : Fin m) :
        (if g u (save x) = s then s else fun _ ↦ false) j = false := by
      split <;> simp [hj]
    simp [he]
  · have he : ¬∀ u, (if g u (save x) = s then s else fun _ ↦ false) j = false := by
      intro h
      simpa [hi,hj] using h i
    simp [he]

theorem merge_bound (hk : 3 ≤ k) (i : Fin m) :
    score k (g i) s ≤ score k (merge k g) s + (1/2:ℝ)^k := by
  refine le_trans ?_ (add_le_add le_rfl (conditional_cost k s hk))
  unfold score chance
  rw [← RandomCheck.indicator,← RandomCheck.indicator,expectation_map,expectation_map,
    ← expectation_add]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (fixedKey (fresh k) s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    have hn := Rows.cost_nonneg k (s,x)
    by_cases hi : g i (save x) = s
    · by_cases hc : Rows.cost k (s,x) < 1
      · simp [hi,merge_correct k s g x hx hc i hi,hn]
      rw [ite_eq_left hi]
      split <;> linarith
    rw [ite_eq_right hi]
    split <;> linarith
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
