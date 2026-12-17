import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedBase

/-! # A gap in fixed-point counts for the original body shifts -/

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

open FormalProof4FHE.BlockBinary

def fixedSet (f : Guess k) (v : View k) :=
  Finset.univ.filter fun a : Secret k ↦ putSignal k f a v = a

theorem fixed_uniform (f : Guess k) :
    (𝔼 x : Batch k, ((fixedSet k f (save x)).card : ℝ)) = 1 := by
  have h (a : Secret k) :
      (𝔼 x : Batch k, if putSignal k f a (save x) = a then (1:ℝ) else 0) =
        𝔼 x : Batch k, if f (save x) = a then (1:ℝ) else 0 := by
    refine Fintype.expect_equiv (Equiv.addRight ((0,sig a) : Batch k)) _ _ fun x ↦ ?_
    rcases x with ⟨A,b⟩
    simp only [put_save,Equiv.coe_addRight,Prod.mk_add_mk,add_zero]
  have hh (v : View k) : ((fixedSet k f v).card : ℝ) =
      ∑ a, if putSignal k f a v = a then (1:ℝ) else 0 := by simp [fixedSet]
  simp only [hh]
  rw [Finset.expect_sum_comm]
  simp_rw [h]
  rw [← Finset.expect_sum_comm]
  simp

theorem fixed_transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |wins j (F j) - packedRate j (putSignal j (F j))|) := by
  simp_rw [← native_linear]
  apply linear_transfer hl (queryPoly B)
  intro j s i
  rw [query_eval]
  exact (Correction.translate (native j) (publicSamples j) (show modulus j = 2^width j by
    unfold modulus; rfl) (fun x ↦ F j x i) (hf j i)
    (0,StoredParity.signal (native j) (publicSamples j) s)).budget (Nat.le_succ _)

theorem base_split (J K : Secret k → View k → ℝ) (f : Guess k)
    (h : ∀ s v, (if putSignal k f s v = s then (1:ℝ) else 0) ≤ J s v + K s v) :
    packedRate k (putSignal k f) ≤ baseMean k J + baseMean k K := by
  rw [packed_mean]
  unfold baseMean
  rw [← expectation_add]
  apply Span.mono_E
  intro H
  rw [← expectation_add]
  apply Span.mono_E
  intro C
  rw [← expectation_add]
  apply Span.mono_E
  intro E
  rw [← expectation_add]
  apply Span.mono_E
  intro e
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  exact h s _

noncomputable def baseAccept (d : View k → Bool) :=
  baseMean k (fun _ v ↦ if d v then 1 else 0)

theorem dense_bound (f : Guess k) (d : View k → Bool)
    (hd : ∀ v, threshold k < ((fixedSet k f v).card : ℝ) → d v = true) :
    packedRate k (putSignal k f) ≤ (1/2:ℝ)^k + baseAccept k d := by
  let J := fun s v ↦ if d v = false ∧ s ∈ fixedSet k f v then (1:ℝ) else 0
  refine (base_split k J (fun _ v ↦ if d v then 1 else 0) f ?_).trans
    (add_le_add (base_light k J (by intros; unfold J; split <;> norm_num) ?_) le_rfl)
  · intro s v
    cases hv : d v <;> simp [J,hv,fixedSet]; split <;> norm_num
  · intro v
    cases hv : d v with
    | true => simp [J,hv]; unfold threshold; positivity
    | false =>
      have hc : ((fixedSet k f v).card : ℝ) ≤ threshold k :=
        le_of_not_gt fun h ↦  Bool.false_ne_true (hv.symm.trans (hd v h))
      simpa [J,hv] using hc

noncomputable def uniformAccept (d : View k → Bool) :=
  𝔼 x : Batch k, if d (save x) then (1:ℝ) else 0

theorem sparse_bound (f : Guess k) (d : View k → Bool)
    (hd : ∀ v, d v = true → (2:ℝ)^k ≤ ((fixedSet k f v).card : ℝ)) :
    uniformAccept k d ≤ (1/2:ℝ)^k := by
  rw [div_pow,one_pow,le_div_iff₀ (by positivity : (0:ℝ) < 2^k),← fixed_uniform k f,
    uniformAccept,Finset.expect_mul]
  apply Finset.expect_le_expect
  intro x _
  split
  · rw [one_mul]; exact hd _ ‹_›
  · rw [zero_mul]; positivity

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
