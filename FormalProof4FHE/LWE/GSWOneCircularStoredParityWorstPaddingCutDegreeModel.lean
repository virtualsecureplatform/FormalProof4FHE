import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDegrees

/-! # An affine representative of every vector of product degrees -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)


theorem degree_pair (a b : Fin N) (h : a ≠ b) (z : Z) :
    ∃ x : Edge k → Z, ∀ i, degrees k x i =
      (if a = i then z else 0) + (if b = i then z else 0) := by
  rcases lt_or_gt_of_ne h with ha|ha
  · exact ⟨_,degree_single k a b ha z⟩
  exact ⟨_,fun i ↦ (degree_single k b a ha z i).trans (add_comm _ _)⟩

theorem degree_transfer (hk : 1 ≤ k) (r a : Fin N) (z : Z) :
    ∃ x : Edge k → Z, ∀ i, degrees k x i =
      (if a = i then z else 0) - (if r = i then z else 0) := by
  by_cases h : a = r
  · exact ⟨0,by simp [h]⟩
  have hn : 3 ≤ N := by
    change 3 ≤ 2*(k+1)^5*1
    have hu : 2^5 ≤ (k+1)^5 := Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨b,hb,hr⟩ : ∃ b : Fin N, a ≠ b ∧ r ≠ b := by
    by_contra! he
    have h₀ := he ⟨0,by omega⟩
    have h₁ := he ⟨1,by omega⟩
    have h₂ := he ⟨2,by omega⟩
    simp only [ne_eq,Fin.ext_iff] at h₀ h₁ h₂
    omega
  obtain ⟨x,hx⟩ := degree_pair k a b hb z
  obtain ⟨y,hy⟩ := degree_pair k r b hr z
  exact ⟨x-y,fun i ↦ by rw [map_sub,Pi.sub_apply,hx,hy,add_sub_add_right_eq_sub]⟩

def linearLabels (v : Fin N → Edge k → Z) (s : Secret k) :=
  ∑ a, if s a then v a else 0

theorem degree_linear (r : Fin N) (z : Z) (v : Fin N → Edge k → Z)
    (hv : ∀ a i, degrees k (v a) i =
      (if a = i then z else 0) - (if r = i then z else 0)) (s : Secret k) (i : Fin N) :
    degrees k (linearLabels k v s) i =
      z * binaryEmbed s i - ((layerIndex k s).val : Z) * (if r = i then z else 0) := by
  rw [linearLabels,map_sum,Finset.sum_apply,layer_cast,Finset.sum_mul]
  have he (a : Fin N) : degrees k (if s a then v a else 0) i =
      (if a = i then z * binaryEmbed s a else 0) -
        binaryEmbed s a * (if r = i then z else 0) := by
    cases ha : s a <;> simp [binaryEmbed,ha,hv]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

structure LabelModel where
  bias : Edge k → Z
  coeff : Fin N → Edge k → Z

def LabelModel.eval (v : LabelModel k) (s : Secret k) := v.bias + linearLabels k v.coeff s

theorem degree_model (hk : 1 ≤ k) (w : Fin (N+1)) :
    ∃ v : LabelModel k, ∀ s : Secret k, layerIndex k s = w →
      degrees k (v.eval k s) = degrees k (productBit k s) := by
  by_cases h : ∃ t, layerIndex k t = w
  · obtain ⟨t,ht⟩ := h
    let r : Fin N := ⟨0,by change 0 < 2*(k+1)^5*1; positivity⟩
    choose v hv using fun a ↦ degree_transfer k hk r a ((w.val:Z)-1)
    refine ⟨⟨productBit k t - linearLabels k v t,v⟩,?_⟩
    intro s hs
    funext i
    simp only [LabelModel.eval,map_add,map_sub,Pi.add_apply,Pi.sub_apply,
      degree_linear k r _ v hv,degree_product,ht,hs]
    abel
  exact ⟨⟨0,0⟩,fun s hs ↦ (h ⟨s,hs⟩).elim⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
