import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitConflict

/-! # Computational binding even given the first secret and all its controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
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

open Correction.Affine.Lossy (noise flood negligible_noise)
local notation "slope" => Prod.fst (Correction.Affine.genuine k)

open Correction.Affine.Rigidity.Public
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open IntervalCover.Circuit.Gates.Validation
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (BatchSize)
attribute [local instance] response_dim

noncomputable def monitor (F : Response k) : Response k := fun s ↦ aligned k (flag k s (F s)) s

theorem monitor_small (F : Response k) (B : Polynomial ℕ)
    (hf : ∀ s, Fits k (F s) (B.eval k)) (s : Secret k) :
    Fits k (monitor k F s) ((queryPoly (flagCost B)).eval k) :=
  aligned_small k _ _ (flag_gates k s _ B (hf s)) s

theorem detect (F : Response k) (s : Secret k) (A : AType) (b : Body k) :
    monitor k F s (save (A,b)) = s ↔
      conflict k s (F s) (save (A - slope,b + residual k s)) := by
  rw [monitor,aligned_save,flag_eq]

theorem uniform_bound (F : Response k) (hk : 3 ≤ k) :
    linearRate k (monitor k F) ≤ (1/2:ℝ)^k := by
  let c (A : AType) := Rows.collisions (Rows.index k) (wideRadius k) A
  have hh : (expectation ($ᵗ AType) fun A ↦ c (A - slope)) ≤ (1/2:ℝ)^k := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact (Fintype.expect_equiv (Equiv.subRight slope) _ c fun _ ↦ rfl).le.trans
      (Rows.margin_rows k hk)
  refine le_trans ?_ hh
  apply Span.mono_E
  intro A
  conv_rhs => rw [← expectation_const secrets (c (A - slope))]
  apply Span.mono_E
  intro s
  conv_rhs => rw [← expectation_const err (c (A - slope))]
  apply Span.mono_E
  intro e
  split
  next h =>
    have hc := (detect k F s _ _).mp h
    have ht := Rows.separated k _ _ _ hc.1 hc.2.1 hc.2.2
    simpa only [raw,readView_storeTranscript] using ht
  unfold c Rows.collisions
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

noncomputable def conflictRate (F : Response k) :=
  expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun s ↦
      if conflict k s (F s) (save (drawBatch k H C E s e)) then (1:ℝ) else 0

theorem conflict_eq (F : Response k) : conflictRate k F = packedRate k (monitor k F) := by
  rw [packed_average]
  simp only [packedAt,detect]
  unfold conflictRate
  symm
  rw [swap secrets]
  apply congrArg (expectation _)
  funext H
  rw [swap secrets]
  apply congrArg (expectation _)
  funext C
  rw [swap secrets]
  apply congrArg (expectation _)
  funext E
  rw [swap secrets]
  rfl

theorem binding (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Response j)
    (hf : ∀ j s, Fits j (F j s) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (conflictRate j (F j))) := by
  have ht := linear_transfer hl (queryPoly (flagCost B)) (fun j ↦ monitor j (F j))
    (fun j ↦ monitor_small j _ B (hf j))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  rw [conflict_eq,abs_sub_comm]
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (uniform_bound j _ hj)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
