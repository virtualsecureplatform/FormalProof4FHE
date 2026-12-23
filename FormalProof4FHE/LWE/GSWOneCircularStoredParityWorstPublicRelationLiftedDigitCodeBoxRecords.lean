import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxBound

/-! # A bound uniform over the choices of directions at each packed record -/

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

theorem rich_mem (r : ℕ) (bs : Blocks) (S : Finset (Secret k)) (s : BitsN)
    (h : richBox k r bs S s) : s ∈ S := by
  induction bs generalizing S with
  | nil => rwa [richBox] at h
  | cons A rest ih =>
    rw [richBox] at h
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    exact (Finset.mem_filter.mp (ih _ (Finset.mem_filter.mp hw).2.2)).1

theorem poor_records (r : ℕ) (bs : Record k → Blocks)
    (h : ∀ b, boxRoom k r (Counts.charge k + k) (bs b))
    (S : Record k → Finset (Secret k)) :
    (∑ b, (poorRoots k r (bs b) (S b)).card) * 2^k ≤ allCount := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^(Counts.charge k))
  rw [← mul_assoc,mul_comm _ (∑ _, _),mul_assoc,← pow_add,Finset.sum_mul]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun b _ ↦ poor_bound k r _ (bs b) (h b) (S b))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (record_card k)

theorem rich_average (r : ℕ) (bs : Record k → Blocks)
    (h : ∀ b, boxRoom k r (Counts.charge k + k) (bs b))
    (S : Record k → Finset (Secret k)) (c : BitsN → Record k) :
    (expectation secrets fun s ↦ if s ∈ S (c s) then (1:ℝ) else 0) ≤
      (expectation secrets fun s ↦ if richBox k r (bs (c s)) (S (c s)) s then (1:ℝ) else 0) +
        (1/2:ℝ)^k := by
  let J := fun s : BitsN ↦ if s ∈ poorRoots k r (bs (c s)) (S (c s)) then (1:ℝ) else 0
  have hj : expectation secrets J ≤ (1/2:ℝ)^k := by
    have hu : (Finset.univ.filter fun s ↦ s ∈ poorRoots k r (bs (c s)) (S (c s))) ⊆
        Finset.univ.biUnion (fun b ↦ poorRoots k r (bs b) (S b)) :=
      fun s hs ↦ Finset.mem_biUnion.mpr ⟨c s,Finset.mem_univ _,(Finset.mem_filter.mp hs).2⟩
    have hm := (Finset.card_le_card hu).trans Finset.card_biUnion_le
    rw [SquaredBias.expectation_uniform_eq_sum_div,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    simp only [J,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mul_le_mul_right (2^k) hm).trans (poor_records k r bs h S)
  refine le_trans ?_ (add_le_add le_rfl hj)
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  unfold J
  by_cases hs : s ∈ S (c s) <;>
    by_cases hr : richBox k r (bs (c s)) (S (c s)) s <;> simp [poorRoots,hs,hr]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
