import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountBudget

/-! # Charging fixed mask measurements separately from the selected signals -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open scoped Classical
open Correction.Affine.Rigidity.Public (swap)


variable {r : ℕ} (W : Plan k r)

def usesPlan : Prop :=
  ∀ (Y : Table k), invisible k W Y → (∀ j, I j = true → ∀ i, Y i j = 0) →
    ∀ A y, f (save (A + Y,y)) = f (save (A,y))

noncomputable def combined (r b : ℕ) := (((M * 2^r : ℕ) : ℝ) + b) / 2^N

theorem all_records (hp : usesPlan k I f W) (a : Secret k → Body k)
    {U : Type} [Fintype U] (A : U → Table k) (c : Secret k → U) (d : U → Body k) :
    (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ AType) fun B ↦
      if f (save (fill k I (A (c s)) (d (c s)) (B,binaryEmbed s ᵥ* B + a s))) = s
      then (1:ℝ) else 0) ≤ combined k r (Fintype.card U) := by
  let q := fun X : Batch k ↦ f (save X)
  have hh : partialRead k I q (fun _ ↦ W) := by
    intro t Y hy hz B y
    simp only [q,hp Y hy hz]
  let L := fun X : Batch k ↦ fun u ↦ q (fill k I (A u) (d u) X)
  have hm : measured k L (fun _ ↦ W) := by
    intro t Y hy B y
    have he (u : U) := filled k I q (fun _ ↦ W) hh (A u) (d u) (t u) Y hy B y
    exact funext_iff.trans ((forall_congr' he).trans funext_iff.symm)
  have hb := law_hit_bound k L (fun p ↦ Finset.univ.image p) (tape k a) (by
    intro s t h
    rw [tape,expectation_map,leaf k L s t h,flat_uniform])
    _ (Fintype.card U) (measured_card k L _ hm)
    (fun t ↦ Finset.card_image_le.trans (by simp))
  refine le_trans ?_ hb
  apply Span.mono_E
  intro s
  rw [tape,expectation_map]
  apply Span.mono_E
  intro B
  split
  next h => exact le_of_eq (ite_eq_left (Finset.mem_image.mpr
    ⟨c s,Finset.mem_univ _,h⟩)).symm
  split <;> norm_num

variable {U : Type} [Fintype U] (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j)

local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)


include ht in
theorem separate_fixed (hp : usesPlan k I f W) (H : HType) (C : Seed k) (E : AType) (e : Body k) :
    (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ AType)
      fun B ↦ hit k I (adjust k f (slope k I tag P) s) H (embedRows k C) E B s e) ≤
      combined k r (Fintype.card (Record k × U)) := by
  let a := fun s ↦ e + signal (native k) (publicSamples k) s
  let c := fun s ↦ (counts k C s,tag s)
  let d := fun u : Record k × U ↦ (liftRecord k u.1 ᵥ* H) + (e + out u.2)
  let A := fun u : Record k × U ↦ embedRows k C*H+E - P u.2
  refine le_trans ?_ (all_records k I f W hp a A c d)
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro B
  have he : joinBody k I ((binaryEmbed s ᵥ* embedRows k C) ᵥ* H) (binaryEmbed s ᵥ* B) +
      e + signal (native k) (publicSamples k) s - binaryEmbed s ᵥ* slope k I tag P s =
      joinBody k I (d (c s)) (binaryEmbed s ᵥ* B + a s) := by
    rw [slope,vec_mix,vecMul_zero]
    funext j
    cases hj : I j
    · simp [a,joinBody,hj,add_assoc]
    simp only [joinBody,hj,ite_true,Pi.add_apply,Pi.sub_apply,d,c,counts_eq,ht s j hj]
    abel
  rw [hit,adjust_save,he,slope,subtract_mask]
  exact le_rfl

include ht in
theorem separate_bound (hp : usesPlan k I f W) : compressedRate k I f (slope k I tag P) ≤ (combined k r (Fintype.card (Record k × U))) := by
  unfold compressedRate compressed
  simp only [Correction.Affine.Lossy.check]
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const ($ᵗ HType) (combined k r (Fintype.card (Record k × U)))]
  apply Span.mono_E
  intro H
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const (seeds k) (combined k r (Fintype.card (Record k × U)))]
  apply Span.mono_E
  intro C
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const Z (combined k r (Fintype.card (Record k × U)))]
  apply Span.mono_E
  intro E
  simp only [PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,
    ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff]
  change (expectation ($ᵗ AType) fun B ↦ expectation ($ᵗ Secret k) fun s ↦
    expectation err (hit k I (adjust k f (slope k I tag P) s) H (embedRows k C) E B s)) ≤ _
  rw [swap]
  simp_rw [swap ($ᵗ AType) err]
  rw [swap]
  conv_rhs => rw [← expectation_const err (combined k r (Fintype.card (Record k × U)))]
  exact Span.mono_E _ fun e ↦ separate_fixed k I f W tag P out ht hp H C E e


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
