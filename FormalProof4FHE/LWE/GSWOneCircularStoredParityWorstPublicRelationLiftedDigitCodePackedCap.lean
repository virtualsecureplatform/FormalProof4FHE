import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedCount

/-! # Negligible capped sampling probability on compressed views -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology
variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (U : ∀ j, Generator j) (P B T : Polynomial ℕ)
  (hl : Hard size)
  (hf : ∀ j, Fits j (F j) (P.eval j))
  (hsamp : ∀ j, Sampler.Gates.Small j (U j) B)
include hl hf hsamp

theorem probe_transfer (a : ∀ j, Seeds (dimension j) (T.eval j)) (i : ∀ j, Fin (T.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |probeMean j (plan j) (F j) (U j) (a j) (i j) -
        refRate j (plan j) (F j) (U j) (a j) (i j)|) := by
  exact base_uniform hl (Sampler.Gates.budget P B T)
    (fun j v ↦ Sampler.test (Feedback.step j (plan j) (F j) v) (U j v) (a j) (i j))
    (fun j ↦ Sampler.Gates.compiled j _ _ _ (hf j) (hsamp j) T _ _)

variable (C : ∀ j, Secret j → View j → ℝ) (hnn : ∀ j s v, 0 ≤ C j s v)
  (hsmall : negligible (fun j ↦ ENNReal.ofReal (baseMean j (C j))))
include hnn hsmall

theorem cap_truncated (hlp : ∀ j, 0 < T.eval j) :
    negligible (fun j ↦ ENNReal.ofReal
      (capMean j (plan j) (F j) (U j) (C j) - 1 / ((T.eval j : ℕ) : ℝ))) := by
  choose a i hi using fun j ↦ cap_finite j (plan j) (F j) (U j) (C j) (hnn j) (T.eval j) (hlp j)
  have hs : negligible (fun j ↦ ENNReal.ofReal
      (((T.eval j : ℕ) : ℝ) * baseMean j (C j))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hsmall T)
    intro j
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine negligible_of_le ?_ (negligible_ofReal_add (probe_transfer F plan U P B T hl hf hsamp a i) hs)
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr (hi j))

theorem cap_secure :
    negligible (fun j ↦ ENNReal.ofReal (capMean j (plan j) (F j) (U j) (C j))) := by
  let r := fun j ↦ capMean j (plan j) (F j) (U j) (C j)
  have hr (j) : 0 ≤ r j := by
    rw [← base_constant j 0]
    exact base_mono j fun s v ↦ Sampler.Capped.nonneg _ _ _ (hnn j s v)
  rw [negligible_ofReal_iff hr]
  intro b
  let M' : Polynomial ℕ := (Polynomial.X + 1)^(b+1)
  have hp (j) : 0 < M'.eval j := by simp [M']
  let u := fun j ↦ max (r j - 1 / ((M'.eval j : ℕ) : ℝ)) 0
  have hu (j) : 0 ≤ u j := le_max_right _ _
  have hn : negligible (fun j ↦ ENNReal.ofReal (u j)) := by
    refine negligible_of_le ?_ (cap_truncated F plan U P B M' hl hf hsamp C hnn hsmall hp)
    intro j
    unfold u r
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  have ht := (negligible_ofReal_iff hu).mp hn b
  have hs : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hs
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hr j)) ?_ hj
  refine Eventually.of_forall fun j ↦ ?_
  have he : r j ≤ u j + 1 / ((M'.eval j : ℕ) : ℝ) := sub_le_iff_le_add.mp (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hex : ((M'.eval j : ℕ) : ℝ) = ((j:ℝ)+1)^(b+1) := by simp [M']
  rw [hex,pow_succ,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
