import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleModel

/-! # Pseudorandomness after random anchored four-cycle shifts -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)

variable (D : ViewObserver k)

noncomputable def score := 𝔼 z : Piv, test k D (project k z)

theorem split (hk : 7 ≤ k) :
    score k D = ∑ j : Fin (N+1), 𝔼 z : Piv, expectation ($ᵗ Secret k) fun s ↦
      if Holds k (layer k j) s then centered k (adjusted k (project k z)) (readout k D) s
      else 0 := by
  unfold score test Leakage.gap
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro z _
  simp only [expectation]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨j,hj,hu⟩ := layer_unique k hk s
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left hj]
  · intro i _ hi
    rw [ite_eq_right (fun h ↦ hi (hu i h)),mul_zero]
  simp

theorem estimate (hk : 7 ≤ k) {ε : ℝ}
    (h : ∀ L, (∀ a ∈ L, Admissible k a) → ∀ z, |part k D 0 L z| ≤ ε) :
    |score k D| ≤ ((N+1:ℕ) : ℝ) * ε := by
  rw [split k D hk]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _ : Fin (N+1), ε) (Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
  obtain ⟨w,hw⟩ := patch k hk j
  refine le_trans (b := |𝔼 z : Piv, part k D 0 (layer k j) (w + (0,expand k (project k z)))|)
    (le_of_eq (congrArg abs ?_)) ?_
  · unfold part
    rw [switch,switch]
    apply congrArg (expectation _)
    funext s
    by_cases hs : Holds k (layer k j) s
    · symm
      refine Fintype.expect_equiv (Equiv.subRight (sig s)) _ _ fun z ↦ ?_
      simp only [hs,ite_true,response,centered,show (Equiv.subRight (sig s)) z = z - sig s from rfl,hw s hs,zero_add]
    simp [hs]
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ h _ ?_ _
  simp only [layer,List.mem_singleton]
  rintro _ rfl
  exact admissible_overlap k hk _ _

open Tangent.Clique.Direct.Flip.Original (size size_eq)

theorem secure (hl : Hard dimension) (P : Polynomial ℕ)
    (O : ∀ j, ViewObserver j) (ho : Small O P) :
    negligible (fun j ↦ ENNReal.ofReal |score j (O j)|) := by
  obtain ⟨ε,he,hu⟩ := simultaneous hl P
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul he (size+1))
  filter_upwards [Filter.eventually_ge_atTop 7] with j hj
  apply (ENNReal.ofReal_le_ofReal (estimate j (O j) hj (hu j _ (ho j)))).trans
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    Polynomial.eval_add,Polynomial.eval_one,size_eq]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
