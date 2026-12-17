import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixEnvelope

/-! # Sharper recovery threshold on the unchanged full key -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

theorem quota_saving (hk : 3 ≤ k) : quota k * (scale k)^D ≤ 2^(charge k + k) := by
  have hs : 4 * D + 1 ≤ 5 * scale k ^ 3 := by
    have hp : 0 < scale k ^ 3 := by unfold scale; positivity
    unfold size
    omega
  have hn : (4 * D + 1) * scale k ≤ N := by
    rw [dimension_exact]
    refine (Nat.mul_le_mul_right _ hs).trans ?_
    have ht : 5 ≤ 2 * scale k := by unfold scale; omega
    exact le_trans (by ring_nf; exact le_rfl : 5 * scale k ^ 3 * scale k ≤ 5 * scale k ^ 4)
      ((Nat.mul_le_mul_right _ ht).trans (le_of_eq (by ring)))
  rw [quota,bandCard,charge,pow_add 2 _ k,mul_right_comm,← mul_pow,
    Nat.mul_comm D _,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (hn.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le) _)

theorem fits_quota (hk : 31 ≤ k) : quota k ≤ 2^N := by
  have hh := quota_saving k (by omega)
  refine (Nat.le_mul_of_pos_right _ (by unfold scale; positivity : 0 < (scale k)^D)).trans
    (hh.trans (Nat.pow_le_pow_right (by decide) ((charge_bound k hk).trans ?_)))
  rw [dimension_exact]
  exact (Nat.pow_le_pow_right (by unfold scale; omega) (by decide : 4 ≤ 5)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem envelope_pos (hk : 31 ≤ k) : 0 ≤ envelope k G s := by
  apply quota_upper
  have he : (Finset.univ.filter fun u ↦ (0:ℝ) ≤ linearAt k (G u) s) = Finset.univ :=
    Finset.filter_true_of_mem fun u _ ↦ linear_pos k _ _
  rw [he,Finset.card_univ]
  change quota k ≤ Fintype.card (Fin N → Bool)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact fits_quota k hk

def belowQuota : Prop :=
  (alternatives k f s (genuineRate k f s / factor)).card < quota k

noncomputable def remainder :=
  expectation secrets fun t ↦ if belowQuota k f t Q then genuineRate k f t else (0:ℝ)

theorem threshold_point (hk : 31 ≤ k) :
    genuineRate k f s ≤ (if belowQuota k f s Q then genuineRate k f s else (0:ℝ)) +
      factor * envelope k (tangentFamily k f) s := by
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (envelope_pos k _ _ hk))
  next h =>
    rw [zero_add,mul_comm,← div_le_iff₀ (by positivity)]
    apply quota_upper
    rw [← alternatives_count]
    exact le_of_not_gt h

theorem remainder_bound (F : ∀ j, Guess j) (hk : 31 ≤ k) :
    wins k (F k) ≤ remainder k (F k) Q + (((Q+1).eval k : ℕ):ℝ) *
      expectation secrets (envelope k (tangentFamily k (F k))) := by
  rw [← genuine_average,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  have hm : expectation secrets (fun t ↦ factor * envelope k (tangentFamily k (F k)) t) =
      factor * expectation secrets (envelope k (tangentFamily k (F k))) := by
    unfold expectation
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [← hm,remainder,← expectation_add]
  exact Span.mono_E _ fun t ↦ threshold_point k (F k) t Q hk

theorem circular_iff_below_quota (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (remainder j (F j) Q)) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (h B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [← genuine_average,remainder]
    apply Span.mono_E
    intro t
    split
    · exact le_rfl
    rw [genuine_linear]
    exact linear_pos j _ _
  intro h B F hf
  have he := envelope_secure hl (queryPoly B) (fun j ↦ tangentFamily j (F j))
    (fun j ↦ tangent_fits j _ B (hf j))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h B F hf) (scaled (Q+1) he))
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  exact ENNReal.ofReal_le_ofReal (remainder_bound j Q F hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
