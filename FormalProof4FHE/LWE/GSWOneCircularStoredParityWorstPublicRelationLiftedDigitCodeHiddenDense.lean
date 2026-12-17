import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenVariance

/-! # Quantitative concentration and a bounded event on ordinary draws -/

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

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

theorem variance_small (sets : ∀ i, Finset (Fin (dimension i)))
    (hs : ∀ᶠ i in Filter.atTop, (sets i).card + depth i + i ≤ dimension i) :
    negligible (fun i ↦ ENNReal.ofReal (varianceBound i (sets i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add inverse_small
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hs] with i hi
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add le_rfl
  rw [← size_identity]
  simp only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,modulus,
    Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hi

theorem solved_le_anchored (p : Plan k) (g : MatrixReader k)
    (C : CType) (H : HType) (E : AType) (e : Body k) :
    solvedMass k p j g C H E e ≤ anchoredMass k j C := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card fun _ ht ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2.1⟩

noncomputable def denseEvent (p : Plan k) (g : MatrixReader k) (a : ℝ)
    (C : CType) (H : HType) (E : AType) (e : Body k) : ℝ :=
  if 1/4 ≤ anchoredMass k j C ∧ anchoredMass k j C ≤ 3/4 ∧
      a ≤ solvedMass k p j g C H E e then 1 else 0

noncomputable def denseChance (p : Plan k) (g : MatrixReader k) (a : ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦ denseEvent k j p g a C H E e

theorem dense_domination (p : Plan k) (g : MatrixReader k) (a : ℝ) (ha : 0 ≤ a)
    (C : CType) (H : HType) (E : AType) (e : Body k) :
    solvedMass k p j g C H E e ≤ denseEvent k j p g a C H E e +
      12 * (anchoredMass k j C - 1/2)^2 + a := by
  have hb := solved_le_anchored k j p g C H E e
  unfold denseEvent
  split
  next h => linarith [h.2.1,sq_nonneg (anchoredMass k j C - 1/2)]
  next h =>
    by_cases he : a ≤ solvedMass k p j g C H E e
    · by_cases hl : 1/4 ≤ anchoredMass k j C
      · have hu : 3/4 < anchoredMass k j C := lt_of_not_ge fun hu ↦ h ⟨hl,hu,he⟩
        nlinarith [sq_nonneg (anchoredMass k j C - 3/4)]
      nlinarith [sq_nonneg (anchoredMass k j C - 1/4)]
    linarith [sq_nonneg (anchoredMass k j C - 1/2)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
