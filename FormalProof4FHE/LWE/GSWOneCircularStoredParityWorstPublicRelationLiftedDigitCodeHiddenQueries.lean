import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenBranchGame

/-! # Adaptive whole-column queries for a block of outputs on the surviving answers -/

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

local notation "halfN" => scale k ^ 5
local notation "Stages" => Fin (scale k ^ 5 - 2*k + 1)

section Query
variable {O : Type} [DecidableEq O]

/-- A leaf may return a list of at most m values. The query at each internal
node may be chosen separately for every preceding column transcript. -/
inductive ReadsColumns (X : Secret k → AType) (f : Secret k → O) (m : ℕ) :
    ℕ → Finset (Secret k) → Prop where
  | leaf {d S} (h : (S.image f).card ≤ m) : ReadsColumns X f m d S
  | query {d S} (l : Fin M) (h : ∀ w : Fin N → R, ReadsColumns X f m d
      (S.filter fun t ↦ (fun a ↦ X t a l) = w)) : ReadsColumns X f m (d+1) S

theorem column_leaves (X : Secret k → AType) (f : Secret k → O) (m d : ℕ)
    (S : Finset (Secret k)) (hx : ∀ l, ∃ i : Fin N, ∀ t u, t i = u i →
      ∀ a, X t a l = X u a l) (h : ReadsColumns k X f m d S) :
    (S.image f).card ≤ 2^d * m := by
  induction h with
  | @leaf d S h =>
    exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))
  | @query d S l _ ih =>
    obtain ⟨i,hi⟩ := hx l
    let F := fun b ↦ S.filter fun t ↦ t i = b
    have he (b : Bool) : ((F b).image f).card ≤ 2^d * m := by
      let u := fun _ : Fin N ↦ b
      refine le_trans (Finset.card_le_card (Finset.image_mono f ?_)) (ih (fun a ↦ X u a l))
      intro t ht
      obtain ⟨ht,hb⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht,funext (hi t u hb)⟩
    have hs : S ⊆ F false ∪ F true := by
      intro t ht
      cases h : t i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,h⟩)
    refine (Finset.card_le_card (Finset.image_mono f hs)).trans ?_
    rw [Finset.image_union]
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (he false) (he true)).trans_eq
      (by rw [pow_succ]; ring))

end Query

theorem tree_query_lower (g : MatrixReader k) (C : CType) (H : HType) (E : AType) (e : Body k)
    (t : Secret k) (ht : t ∈ treeAnswers k j g C H E e) (i : Stages) (m d : ℕ)
    (h : ReadsColumns k (fun u ↦ matrixInput k (orderedPlan k) j C u H E e)
      (readOnly k (nextBits k i)) m d
      (knownClass k (prefixSet k i) (treeAnswers k j g C H E e)
        (readOnly k (prefixSet k i) t))) :
    2^k < 2^d * m := by
  exact (core_branches k (prefixSet k) (nextBits k) k _ t ht i).trans_le
    (column_leaves k _ _ _ _ _ (one_bit k (orderedPlan k) j C H E e) h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
