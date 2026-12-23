import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointSubset

/-! # Two-sided concentration on the entire deleted block -/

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

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


def atypical (m a : ℕ) :=
  4*(m:ℝ)*(k+1) ≤ (2*(a:ℝ)-m)^2

theorem hit_complement (P : Finset (Fin N)) (s y : Secret k) :
    hitCount k P s y + hitCount k P s (fun i ↦ !y i) = P.card := by
  unfold hitCount
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ P, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      cases ha : s i <;> cases hb : y i <;> simp [hb]
    _ = _ := by simp

theorem typical_half (P : Finset (Fin N)) (hp : 0 < P.card) (s y : Secret k)
    (hn : ¬rareThreshold k P.card (hitCount k P s y))
    (hc : ¬rareThreshold k P.card (hitCount k P s (fun i ↦ !y i))) :
    (2*(hitCount k P s y : ℝ)-P.card)^2 < 2*(P.card:ℝ)*(k+1) := by
  have low (m a : ℕ) (ha : ¬rareThreshold k m a) (hm : 0 < m) (hb : m ≤ 2*a) :
      (2*(a:ℝ)-m)^2 < 2*(m:ℝ)*(k+1) := by
    have h : (2*a-m)^2 < 2*m*(k+1) := lt_of_not_ge (fun h ↦ ha ⟨hm,hb,h⟩)
    have h' : (↑(2*a-m) : ℝ)^2 < 2*(m:ℝ)*(k+1) := by exact_mod_cast h
    rw [Nat.cast_sub hb] at h'
    push_cast at h'
    exact h'
  by_cases h : P.card ≤ 2*hitCount k P s y
  · exact low _ _ hn hp h
  have hh := hit_complement k P s y
  have he := low _ _ hc hp (by omega)
  have heq : 2*(hitCount k P s y : ℝ)-P.card =
      -(2*(hitCount k P s (fun i ↦ !y i) : ℝ)-P.card) := by
    have h' : (hitCount k P s y : ℝ) + hitCount k P s (fun i ↦ !y i) = P.card :=
      by exact_mod_cast hh
    linarith only [h']
  rw [heq,neg_sq]
  exact he

theorem split_atypical (P W : Finset (Fin N)) (hd : Disjoint P W)
    (hp : 0 < P.card) (hw : 0 < W.card) (s y : Secret k) :
    flag (atypical k (P ∪ W).card (hitCount k (P ∪ W) s y)) ≤
      (flag (rareThreshold k P.card (hitCount k P s y)) +
       flag (rareThreshold k P.card (hitCount k P s (fun i ↦ !y i)))) +
      (flag (rareThreshold k W.card (hitCount k W s y)) +
       flag (rareThreshold k W.card (hitCount k W s (fun i ↦ !y i)))) := by
  have h : hitCount k (P ∪ W) s y = hitCount k P s y + hitCount k W s y :=
    Finset.sum_union hd
  have aux (a b c d e : Prop) (he : ¬b → ¬c → ¬d → ¬e → ¬a) :
      flag a ≤ (flag b + flag c) + (flag d + flag e) := by
    unfold flag
    split_ifs <;> first | norm_num1; done | tauto
  apply aux
  intro a b c d
  have h₁ := typical_half k P hp s y a b
  have h₂ := typical_half k W hw s y c d
  rw [atypical,h,Finset.card_union_of_disjoint hd,Nat.cast_add,Nat.cast_add]
  linarith only [h₁,h₂,sq_nonneg ((2*(hitCount k P s y : ℝ)-P.card) -
    (2*(hitCount k W s y : ℝ)-W.card))]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
