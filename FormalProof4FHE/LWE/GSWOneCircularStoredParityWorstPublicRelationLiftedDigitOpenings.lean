import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitBinding

/-! # Two independent public openings of the same prefix -/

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

theorem public_valid (s : Secret k) (X : Batch k) (hx : X ∈ support (freshKey s)) :
    Rows.accepts k X s := by
  have h := Worst.valid k s X hx
  rw [StoredParity.check,decide_eq_true_eq] at h
  intro i
  have hz : sig s (Rows.index k i) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _ (Fin.castLE (Rows.available k) i)
  simpa only [StoredParity.center,Pi.add_apply,hz,add_zero,Function.comp_apply,Pi.sub_apply]
    using h (Rows.index k i)

def opens (f : Guess k) (X : Batch k) := Rows.accepts k X (f (save X))

def diverge (f g : Guess k) (X Y : Batch k) :=
  opens k f X ∧ opens k g Y ∧ f (save X) ≠ g (save Y)

theorem same_prefix (H : HType) (C : Seed k) (E : AType) (e : Body k) (s t : Secret k) (ht : counts k C s = counts k C t)
    (a : Secret k) :
    Rows.accepts k (drawBatch k H C E s e) a ↔ Rows.accepts k (drawBatch k H C E t e) a := by
  unfold Rows.accepts Rows.narrowBox
  apply forall_congr'
  intro i
  change (LatticeCrypto.centeredRepr ((drawBatch k H C E s e).2 (Rows.index k i) -
      (binaryEmbed a ᵥ* (drawBatch k H C E s e).1) (Rows.index k i))).natAbs ≤ _ ↔ _
  have hz (x : Secret k) : residual k x (Rows.index k i) = 0 :=
    no_public k x (Fin.castLE (Rows.available k) i)
  simp only [drawBatch,ht,Function.comp_apply,Pi.sub_apply,variant,Pi.add_apply,hz,add_zero]

theorem solves_opens (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (s : Secret k)
    (hs : solved k G H C E e s) :
    opens k (reader k G) (drawBatch k H C E s e) ∧
      reader k G (save (drawBatch k H C E s e)) = s := by
  have hr : reader k G (save (drawBatch k H C E s e)) = s := by
    simp only [reader,encode,raw,readView_storeTranscript]
    exact hs.2.2
  exact ⟨by unfold opens; rw [hr]; exact public_valid k _ _ hs.1,hr⟩

noncomputable def withinRecord (f g : Guess k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :=
  (∑ s ∈ bucket k C u, ∑ t ∈ bucket k C u,
    if diverge k f g (drawBatch k H C E s e) (drawBatch k H C E t e) then (1:ℝ) else 0) /
      (population k C u)^2

theorem pair_le_public (G : Algorithm k) (H : HType) (C : Seed k) (E : AType) (e : Body k) (u : Record k) :
    paired k G H C E e u ≤ withinRecord k (reader k G) (reader k G) H C E e u := by
  let S := witnesses k G H C E e u
  let T := bucket k C u
  have hsub : S ⊆ T := fun _ h ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
  let D (s t : Secret k) : ℝ := if diverge k (reader k G) (reader k G)
    (drawBatch k H C E s e) (drawBatch k H C E t e) then 1 else 0
  have hn (s t) : 0 ≤ D s t := by unfold D; split <;> norm_num
  unfold paired withinRecord
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ = ∑ _s ∈ S, ((S.card:ℝ) - 1) := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
    _ ≤ ∑ s ∈ S, ∑ t ∈ T, D s t := by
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
      unfold D
      rw [ite_eq_left (show diverge k (reader k G) (reader k G) _ _ from
        ⟨hh.1,ht'.1,by rw [hh.2,ht'.2]; exact hne.symm⟩)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ ↦ Finset.sum_nonneg fun t _ ↦ hn s t)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
