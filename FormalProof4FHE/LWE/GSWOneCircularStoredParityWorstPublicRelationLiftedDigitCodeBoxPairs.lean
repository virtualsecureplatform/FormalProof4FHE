import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenCertified

/-! # Counting pairs of secrets which differ only on a prescribed block -/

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

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

def toggleBlock (w : ↥B → Bool) (s : BitsN) : BitsN :=
  fun i ↦ xor (s i) (fillOnly k B w i)

def unchanged (w : ↥B → Bool) := w = fun _ ↦ false

def overlapSet (S : Finset (Secret k)) (w : ↥B → Bool) :=
  S.filter fun s ↦ toggleBlock k B w s ∈ S

theorem toggle_out (w : ↥B → Bool) (s : BitsN) (i : Fin N) (hi : i ∉ B) :
    toggleBlock k B w s i = s i := by simp [toggleBlock,fillOnly,hi]

theorem toggle_in (w : ↥B → Bool) (s : BitsN) (i : ↥B) :
    toggleBlock k B w s i = xor (s i) (w i) := by
  simp [toggleBlock,fillOnly,i.property]

theorem toggle_diff (w : ↥B → Bool) (hw : ¬ unchanged k B w) :
    ∃ i ∈ B, ∀ s, toggleBlock k B w s i ≠ s i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  refine ⟨i,i.property,fun s ↦ ?_⟩
  rw [toggle_in]
  have hu : w i = true := Bool.eq_true_of_not_eq_false hi
  cases h : s i <;> simp [hu]

theorem toggle_exists (s t : BitsN)
    (h : readOnly k Bᶜ s = readOnly k Bᶜ t) :
    ∃ w, toggleBlock k B w s = t := by
  refine ⟨fun i ↦ xor (s i) (t i),?_⟩
  funext i
  by_cases hi : i ∈ B
  · simp [toggleBlock,fillOnly,hi]
  rw [toggle_out k B _ _ _ hi]
  exact congrFun h ⟨i,Finset.mem_compl.mpr hi⟩

theorem toggle_sum (S : Finset (Secret k)) :
    (∑ s ∈ S, ∑ t ∈ S, if readOnly k Bᶜ s = readOnly k Bᶜ t then (1:ℝ) else 0) ≤
      ∑ w, ((overlapSet k B S w).card:ℝ) := by
  have he (w : ↥B → Bool) : ((overlapSet k B S w).card:ℝ) =
      ∑ s ∈ S, ∑ t ∈ S, if toggleBlock k B w s = t then (1:ℝ) else 0 := by
    simp only [Finset.sum_ite_eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      mul_one,overlapSet]
  simp_rw [he]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_le_sum
  intro s _
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_le_sum
  intro t _
  have hn (w : ↥B → Bool) (_ : w ∈ Finset.univ) :
      0 ≤ if toggleBlock k B w s = t then (1:ℝ) else 0 := by split <;> norm_num
  split
  next h =>
    obtain ⟨w,hw⟩ := toggle_exists k B s t h
    exact le_trans (ite_eq_left hw).symm.le (Finset.single_le_sum hn (Finset.mem_univ w))
  exact Finset.sum_nonneg hn

theorem overlap_pairs (S : Finset (Secret k)) :
    (2:ℝ)^B.card * (S.card:ℝ)^2 ≤ Dcard * ∑ w, ((overlapSet k B S w).card:ℝ) := by
  have he : (2:ℝ)^B.card * Fintype.card (↥(Bᶜ) → Bool) = Dcard := by
    have hn : B.card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    simp only [Secret,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Finset.card_compl,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← pow_add,
      Nat.add_sub_of_le hn]
  rw [← he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (projected_square S (readOnly k Bᶜ)).trans ?_
  exact mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ _)) (toggle_sum k B S)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num)
    (Nat.cast_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
