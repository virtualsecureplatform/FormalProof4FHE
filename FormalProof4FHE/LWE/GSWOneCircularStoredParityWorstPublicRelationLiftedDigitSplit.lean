import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitPreimage

/-! # A uniform ternary SIS verifier for the correlated views -/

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

open TFHE.NoiseBounds LatticeCrypto
local notation "D" => scale k
local notation "Mat" => Matrix (Fin D) (Fin N) R
local notation "Vec" => Fin N → R
local notation "DD" => Fin (size k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Dual (mag half close)
open LeftoverHash
local notation "χ" => RecursiveQuadraticParameters.narrow k
local notation "challenge" => binary D N χ
local notation "boundN" => N * narrowPrecision k
local notation "In" => Mat × Vec
local notation "inputsN" => batch (modulus k) D N W


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Flip.Original (size_eq)

open Disclosure.Selective (codeWires feedPoly extractPoly decodeAt)
local notation "liftBits" => fun A : Mat ↦ embedRows k (bits k A)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "Ct" => Matrix (Fin N) DD R

def splitWin (C : Seed k) (s a b : Secret k) :=
  sameHash k C s a ∧ ternary k (pack k C) (binaryEmbed a - binaryEmbed b)

theorem shared_target (C : Seed k) (s a b : Secret k) (h : splitWin k C s a b) :
    a ≠ b ∧ sameHash k C s b := by
  constructor
  · intro he
    exact h.2.1 (by rw [he,sub_self])
  have he := h.2.2.2
  rw [Matrix.mulVec_sub,sub_eq_zero] at he
  exact he.symm.trans h.1

noncomputable def splitScore (f g : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :=
  (∑ s ∈ bucket k C u, ∑ t ∈ bucket k C u,
    if splitWin k C s (output k f H C E e s) (output k g H C E e t) then (1:ℝ) else 0) /
      (population k C u)^2

theorem pair_le_split (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :
    paired k G H C E e u ≤ splitScore k (reader k G) (reader k G) H C E e u := by
  let S := witnesses k G H C E e u
  let T := bucket k C u
  have hsub : S ⊆ T := fun _ h ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
  let indicatorPair (s t : Secret k) : ℝ := if splitWin k C s
    (output k (reader k G) H C E e s) (output k (reader k G) H C E e t) then 1 else 0
  have hn (s t) : 0 ≤ indicatorPair s t := by unfold indicatorPair; split <;> norm_num
  unfold paired splitScore
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ = ∑ _s ∈ S, ((S.card:ℝ) - 1) := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
    _ ≤ ∑ s ∈ S, ∑ t ∈ T, indicatorPair s t := by
      apply Finset.sum_le_sum
      intro s hs
      have hh := solves_opens k G H C E e s (Finset.mem_filter.mp hs).2.2
      have hpos := Finset.card_pos.mpr ⟨s,hs⟩
      have he : (S.card:ℝ) - 1 = ∑ _t ∈ S.erase s, (1:ℝ) := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem hs,
          Nat.cast_sub hpos,Nat.cast_one]
      rw [he]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset s S).trans hsub) (fun t _ _ ↦ hn s t))
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht
      have ht' := solves_opens k G H C E e t (Finset.mem_filter.mp hm).2.2
      have hc : counts k C s = counts k C t :=
        (Finset.mem_filter.mp hs).2.1.trans (Finset.mem_filter.mp hm).2.1.symm
      have hw : splitWin k C s (output k (reader k G) H C E e s)
          (output k (reader k G) H C E e t) := by
        rw [output,output,hh.2,ht'.2]
        exact ⟨rfl,packed_witness k C s t hne.symm hc⟩
      exact (ite_eq_left hw).symm.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ ↦ Finset.sum_nonneg fun t _ ↦ hn s t)

noncomputable def hitsTarget (f : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k) : ℝ :=
  if sameHash k C s (output k f H C E e s) then 1 else 0

theorem split_marginal (f g : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) :
    (expectation secrets fun s ↦ splitScore k f g H C E e (counts k C s)) ≤
      expectation secrets (hitsTarget k f H C E e) := by
  rw [← local_mean k C (hitsTarget k f H C E e)]
  apply Span.mono_E
  intro s
  let u := counts k C s
  have hp : 0 < population k C u := population_pos k C s
  change splitScore k f g H C E e u ≤ localMean k C (hitsTarget k f H C E e) u
  unfold splitScore localMean
  rw [pow_two]
  conv_rhs => rw [← mul_div_mul_right _ _ hp.ne',Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hp.le hp.le)
  apply Finset.sum_le_sum
  intro t _
  have he : hitsTarget k f H C E e t * population k C u =
      ∑ _r ∈ bucket k C u, hitsTarget k f H C E e t := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [he]
  apply Finset.sum_le_sum
  intro r _
  unfold hitsTarget
  split
  next h => rw [ite_eq_left h.1]
  split <;> norm_num


noncomputable def splitRate (f g : Guess k) :=
  expectation ($ᵗ HType) fun H ↦ expectation ($ᵗ Mat) fun A ↦
    expectation Z fun E ↦ expectation err fun e ↦ expectation secrets fun s ↦
      splitScore k f g H (bits k A) E e (counts k (bits k A) s)

theorem split_mean (f g : Guess k) :
    splitRate k f g = expectation ($ᵗ HType) fun H ↦ expectation (seeds k) fun C ↦
      expectation Z fun E ↦ expectation err fun e ↦
        expectation secrets fun s ↦ splitScore k f g H C E e (counts k C s) := by
  unfold splitRate
  apply congrArg (expectation _)
  funext H
  rw [← expectation_congr_evalDist (uniform_matrix k),expectation_map]
  simp only [bits_pack]

theorem double_le_split (G : Algorithm k) :
    doubleRate k G ≤ splitRate k (reader k G) (reader k G) := by
  rw [split_mean]
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro C
  apply Span.mono_E
  intro E
  apply Span.mono_E
  intro e
  exact Span.mono_E _ fun s ↦ pair_le_split k G H C E e _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
