import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenSpread

/-! # The remaining event requires many different correct projections but rare compatible substitutions -/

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

variable (p : Plan k) (g : MatrixReader k)

noncomputable def spreadEvent (b : ℕ) (a c : ℝ)
    (C : CType) (H : HType) (E : AType) (e : Body k) : ℝ :=
  if 2^b < (projections k T j p g C H E e).card ∧ substitutionRate k T j p g C H E e < c
    then denseEvent k j p g a C H E e else 0

noncomputable def spreadChance (b : ℕ) (a c : ℝ) :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    hiddenMean k T fun C ↦ spreadEvent k T j p g b a c C H E e

theorem spread_le (b : ℕ) (a c : ℝ) :
    spreadChance k T j p g b a c ≤ denseChance k T j p g a := by
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  apply hidden_mono
  intro C
  unfold spreadEvent denseEvent
  split_ifs <;> norm_num

theorem spread_point (b : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (C : CType) (H : HType) (E : AType) (e : Body k) :
    denseEvent k j p g (1/a) C H E e ≤ spreadEvent k T j p g b (1/a) (1/c) C H E e +
      a^2 * projectedLoss k T j b C + c * substitutionRate k T j p g C H E e := by
  have hx : 0 ≤ a^2 * projectedLoss k T j b C := by
    have hm := match_nonneg k T j C
    unfold projectedLoss
    positivity
  have hy : 0 ≤ c * substitutionRate k T j p g C H E e := by
    apply mul_nonneg hc.le
    conv_lhs => rw [← expectation_const secrets (0:ℝ)]
    apply Span.mono_E
    intro u
    split <;> norm_num
  unfold spreadEvent
  split
  · linarith
  next h =>
    unfold denseEvent
    split
    next hd =>
      by_cases hb : (projections k T j p g C H E e).card ≤ 2^b
      · have hl := (pow_le_pow_left₀ (by positivity) hd.2.2 2).trans
          (projection_loss k T j p g C H E e b hb)
        rw [div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm] at hl
        linarith
      have hs : 1/c ≤ substitutionRate k T j p g C H E e :=
        le_of_not_gt fun he ↦ h ⟨lt_of_not_ge hb,he⟩
      rw [div_le_iff₀ hc,mul_comm] at hs
      linarith
    linarith

theorem spread_bound (hj : j ∉ T) (b : ℕ) (hb : b+k ≤ scale k ^ 5)
    (ht : b+T.card+depth k+k ≤ N) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (B : Polynomial ℕ) (hg : Reads k g (B.eval k)) {ε : ℝ}
    (h : ∀ f, SmallFinder k f ((feedPoly+B).eval k) → compatibleRate k T j f ≤ ε) :
    denseChance k T j p g (1/a) ≤ spreadChance k T j p g b (1/a) (1/c) +
      a^2 * ((1/2:ℝ)^k + (1/2:ℝ)^k) + c * ε := by
  have he (H : HType) (E : AType) (e : Body k) :
      hiddenMean k T (fun C ↦ denseEvent k j p g (1/a) C H E e) ≤
        hiddenMean k T (fun C ↦ spreadEvent k T j p g b (1/a) (1/c) C H E e) +
          a^2 * ((1/2:ℝ)^k + (1/2:ℝ)^k) + c * ε := by
    refine (hidden_mono k T (fun C ↦ spread_point k T j p g b a c ha hc C H E e)).trans ?_
    rw [hidden_add,hidden_add,hidden_factor,hidden_factor]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (projection_mean k T j hj b hb ht) (sq_nonneg _))) (mul_le_mul_of_nonneg_left
        (substitution_mean k T j p g H E e B hg h) hc.le)
  rw [denseChance,spreadChance]
  refine (Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦ he H E e).trans_eq ?_
  simp only [expectation_add,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
