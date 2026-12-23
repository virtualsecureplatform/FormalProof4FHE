import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotErased

/-! # Hardness of completable binary outputs with prescribed erasures -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

variable (T : Finset (Fin (dimension k))) (ht : T.card + depth k ≤ size k)

noncomputable def completionRate (j : Fin N) (g : Finder k) :=
  𝔼 C, if completable k T j C (g C) then (1:ℝ) else 0

noncomputable def partialSolver (X : CType) (g : Finder k) (B : Columns k) :=
  pad k (omitRows k T (g (injectSIS k T ht X B)))

noncomputable def partialPoly (P : Polynomial ℕ) :=
  (Polynomial.X + 1)^2 * (exchangeCost + P + 0 + 1)

theorem partial_gates (X : CType) (g : Finder k) (P : Polynomial ℕ)
    (hg : SmallFinder k g (P.eval k)) (a : Coords k) :
    Has (matrixWires k) W (fun B ↦ partialSolver k T ht X g B a) ((partialPoly P).eval k) := by
  rcases a with _|i|_
  · exact (constant (0:R)).budget (Nat.zero_le _)
  · by_cases hi : i ∈ T
    · simp only [partialSolver,pad,Sum.elim_inr,Sum.elim_inl,omitRows,ite_eq_left hi]
      exact (constant _).budget (Nat.zero_le _)
    have hf := (hg i).subst (injectSIS k T ht X)
    unfold pull at hf
    rw [Set.image_singleton] at hf
    have ha := (exchange_gates k T ht X).series hf
    simp only [partialSolver,pad,Sum.elim_inr,Sum.elim_inl,omitRows,ite_eq_right hi,
      binaryEmbed,partialPoly,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_X]
    exact IntervalCover.Circuit.Gates.Validation.select ha (constant (1:R))
  exact (constant (0:R)).budget (Nat.zero_le _)

include ht in
theorem partial_fix (j : Fin N) (hj : j ∉ T) (g : Finder k) :
    ∃ X, completionRate k T j g ≤
      successOn k (fun B ↦ pure (partialSolver k T ht X g B)) ($ᵗ Columns k) := by
  let v := fun X ↦ successOn k (fun B ↦ pure (partialSolver k T ht X g B)) ($ᵗ Columns k)
  obtain ⟨X,_,hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨X,le_trans ?_ (b := 𝔼 U, v U) ?_⟩
  · rw [completionRate,erased_mean k T ht]
    apply Finset.expect_le_expect
    intro U _
    unfold v successOn
    rw [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    apply Finset.expect_le_expect
    intro B _
    simp only [checkSolution,map_pure,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq]
    split
    next h =>
      rw [partialSolver,ite_eq_left (omitted_solves k T ht j hj U B _ h)]
    split <;> norm_num
  simpa using Finset.expect_le_expect (s := Finset.univ) hx

theorem partial_secure (hs : UniformSIS) (P : Polynomial ℕ)
    (U : ∀ j, Finset (Fin (dimension j))) (l : ∀ j, Fin (dimension j))
    (hu : ∀ j, (U j).card + depth j ≤ size j) (hl : ∀ j, l j ∉ U j)
    (G : ∀ j, Finder j) (hg : ∀ j, SmallFinder j (G j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (completionRate j (U j) (l j) (G j))) := by
  choose X hx using fun j ↦ partial_fix j (U j) (hu j) (l j) (hl j) (G j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hx j))
    (hs _ ⟨partialPoly P,fun j ↦ partialSolver j (U j) (hu j) (X j) (G j),fun _ ↦ rfl,
      fun j ↦ partial_gates j _ _ _ _ P (hg j)⟩)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
