import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotPartial

/-! # Uniqueness of the completion outside a small exceptional event -/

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

def fillOnly (x : T → Bool) : Secret k :=
  fun i ↦ if hi : i ∈ T then x ⟨i,hi⟩ else false

def readOnly (s : Secret k) : T → Bool := fun i ↦ s i

def ambiguous (C : CType) :=
  ∃ x y : T → Bool, fillOnly k T y ∈ alternatives k (fillOnly k T x) C

theorem completion_unique (C : CType) (hc : ¬ ambiguous k T C) (s t : Secret k)
    (he : agreesOff k T s t) (hs : imageOf k C s = imageOf k C t) : s = t := by
  let u := fillOnly k T (readOnly k T s)
  let v := fillOnly k T (readOnly k T t)
  have hv : binaryEmbed u - binaryEmbed v = (binaryEmbed s - binaryEmbed t : Fin N → R) := by
    funext i
    by_cases hi : i ∈ T
    · simp [u,v,fillOnly,readOnly,hi,binaryEmbed]
    simp [u,v,fillOnly,hi,binaryEmbed,he i hi]
  have hi : imageOf k C u = imageOf k C v := by
    apply sub_eq_zero.mp
    rw [imageOf,imageOf,← sub_vecMul,hv,sub_vecMul]
    exact sub_eq_zero.mpr hs
  have hu : u = v := by
    by_contra hn
    exact hc ⟨readOnly k T s,readOnly k T t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hi⟩⟩
  funext i
  by_cases hm : i ∈ T
  · simpa [u,v,readOnly,fillOnly,hm] using congrFun hu i
  exact he i hm

noncomputable def ambiguousRate :=
  expectation matrices fun C ↦ if ambiguous k T C then (1:ℝ) else 0

theorem ambiguous_bound : Q * ambiguousRate k T ≤ (2:ℝ)^(2*T.card) := by
  let F := fun p : (↥T → Bool) × (↥T → Bool) ↦ fun C ↦
    if fillOnly k T p.2 ∈ alternatives k (fillOnly k T p.1) C then (1:ℝ) else 0
  have he : ambiguousRate k T ≤ expectation matrices fun C ↦ ∑ p, F p C := by
    apply Span.mono_E
    intro C
    have hn (p) : 0 ≤ F p C := by unfold F; split <;> norm_num
    split
    next h =>
      obtain ⟨x,y,hxy⟩ := h
      exact (show 1 ≤ F (x,y) C by simp [F,hxy]).trans
        (Finset.single_le_sum (f := fun p ↦ F p C) (fun p _ ↦ hn p) (Finset.mem_univ (x,y)))
    exact Finset.sum_nonneg fun p _ ↦ hn p
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Q)).trans ?_
  rw [Span.sum_E matrices F,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun p ↦ fun _ ↦ opening_mass k (fillOnly k T p.1) (fillOnly k T p.2))).trans_eq ?_
  simp [two_mul,pow_add]

include ht in
theorem ambiguous_tiny : ambiguousRate k T ≤ (1/2:ℝ)^k := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Q)
  refine (ambiguous_bound k T).trans ?_
  rw [hash_card,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold size depth at ht
  have hs : k + 1 = scale k := rfl
  generalize scale k = n at *
  have hx : 2 * n^3 + k ≤ n^5 + 2 * n^2 := by
    subst n
    ring_nf
    omega
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
