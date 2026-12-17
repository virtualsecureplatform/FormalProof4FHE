import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenList

/-! # Bounding the contribution of covered partial answers to fresh GSW recovery -/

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
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))
local notation "IndexSet" m:arg => ((Fin D → R) × Fin m)
local notation "Lists" m:arg => (HType → AType → Body k → IndexSet m → Finder k)

noncomputable def overflow (p : Plan k) (g : MatrixReader k) {m : ℕ} (menu : Lists m) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦
      (((solvedVectors k p j g C H E e).card -
        (acceptedList k T j (menu H E e) C).card : ℕ) : ℝ) / Q

theorem hidden_add (F G : CType → ℝ) :
    hiddenMean k T (fun C ↦ F C + G C) = hiddenMean k T F + hiddenMean k T G := by
  simp only [hiddenMean,expectation_add]

theorem overflow_le (p : Plan k) (g : MatrixReader k) {m : ℕ} (menu : Lists m) :
    overflow k T j p g menu ≤ hiddenLoad k T j p g := by
  rw [hidden_noise_first]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply hidden_mono
  intro C
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem hidden_cover_bound (p : Plan k) (g : MatrixReader k) {m : ℕ} (menu : Lists m)
    {ε : ℝ} (h : ∀ H E e a, compatibleRate k T j (menu H E e a) ≤ ε) :
    hiddenLoad k T j p g ≤ overflow k T j p g menu + m * ε := by
  rw [hidden_noise_first,overflow]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ HType) ((m:ℝ)*ε)]
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  conv_rhs => rhs; rw [← expectation_const Z ((m:ℝ)*ε)]
  rw [← expectation_add]
  apply Span.mono_E
  intro E
  conv_rhs => rhs; rw [← expectation_const err ((m:ℝ)*ε)]
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  refine le_trans ?_ (add_le_add le_rfl (list_mean k T j (menu H E e) (h H E e)))
  rw [← hidden_add]
  apply hidden_mono
  intro C
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (solvedVectors k p j g C H E e).card ≤
    (solvedVectors k p j g C H E e).card - (acceptedList k T j (menu H E e) C).card +
      (acceptedList k T j (menu H E e) C).card by omega)

theorem few_uncovered (p : Plan k) (g : MatrixReader k) {m : ℕ} (menu : Lists m)
    (h : ∀ C H E e, (solvedVectors k p j g C H E e).card ≤
      capacity k + (acceptedList k T j (menu H E e) C).card) :
    overflow k T j p g menu ≤ (1/2:ℝ)^k := by
  conv_rhs => rw [← expectation_const ($ᵗ HType) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const Z ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro E
  conv_rhs => rw [← expectation_const err ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro e
  conv_rhs => rw [← hidden_const k T ((1/2:ℝ)^k)]
  apply hidden_mono
  intro C
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_iff_le_add.mpr
    (h C H E e))) (by positivity)).trans (capacity_ratio k)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
