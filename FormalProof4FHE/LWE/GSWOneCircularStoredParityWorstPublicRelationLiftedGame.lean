import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedGates

/-! # Equivalence with finding any short relation on the matrix alone -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

noncomputable def distribution := encode k <$> real (native k) N pub (fresh k)

noncomputable def success (G : Algorithm k) :=
  expectation (distribution k) fun T ↦ if validVec k T (G T) then (1:ℝ) else 0

theorem sound (hk : 3 ≤ k) (G : Algorithm k) :
    success k G ≤ wins k (decode k ∘ unsigned k G) + (1/2:ℝ)^k := by
  let g : Solver k := fun v ↦ pair k (G (encode k v))
  have he : decode k ∘ unsigned k G = decode k ∘ g := by
    funext v i
    apply Bool.eq_iff_iff.mpr
    change decide (G (encode k v) (inr (inl i)) ≠ 0) = true ↔
      decide (-G (encode k v) (inr (inl i)) ≠ 0) = true
    rw [decide_eq_true_eq,decide_eq_true_eq,neg_ne_zero]
  rw [he,success,distribution,expectation_map]
  refine le_trans ?_ (upper k g hk)
  apply Span.mono_E
  intro v
  split
  next h => rw [ite_eq_left (show accepts k (raw k v) (g v) from project k hk _ _ h)]
  split <;> norm_num

theorem completeness (f : Guess k) : wins k f ≤ success k (complete k f) := by
  rw [success,distribution,expectation_map,expectation_congr_evalDist (real_normalized _ _ _ _),
    mean_score,Span.bind_E]
  apply Span.mono_E
  intro s
  rw [score,chance,← RandomCheck.indicator,expectation_map,Span.bind_E]
  simp only [expectation_pure,encode,raw,readView_storeTranscript,complete,read,extract_table]
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  let p := fixedRealView (p := pub) (native k) (fresh k) s
  by_cases hx : X ∈ support p
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    next h =>
      rw [h,ite_eq_left (planted k s X hx)]
    split <;> norm_num
  unfold p at hx
  simp [probOutput_eq_zero_of_not_mem_support hx]

def Hardness : Prop :=
  ∀ (B : Polynomial ℕ) (G : ∀ j, Algorithm j), (∀ j, FitsAll j (G j) (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (G j)))


theorem equivalent : OneWay ↔ Hardness := by
  let w : Polynomial ℕ := (Polynomial.X + 1)^2
  have hw (j : ℕ) : w.eval j = width j := by
    simp only [w,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  constructor
  · intro ho B G hg
    have hf : ∀ j, Fits j (decode j ∘ unsigned j (G j))
        ((B + w + (B + w) + 1 + 1 + 0 + 1).eval j) := by
      intro j
      simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,hw]
      exact decode_small j _ (small_unsigned j _ (hg j))
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (ho _ _ hf)
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact ENNReal.ofReal_le_ofReal (sound j hj (G j))
  intro h B F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (completeness j (F j)))
    (h (cost B) (fun j ↦ complete j (F j)) (fun j ↦ complete_gates j _ B (hf j)))

theorem circular_iff_matrix (hl : Hard dimension) : Circular ↔ Hardness :=
  (circular_iff_oneWay hl).trans equivalent

theorem failure_iff_matrix (hl : Hard dimension) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j))) := by
  rw [circular_iff_matrix hl]
  unfold Hardness
  simp only [not_forall,exists_prop]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
