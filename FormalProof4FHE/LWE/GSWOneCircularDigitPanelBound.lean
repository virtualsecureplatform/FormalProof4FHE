import FormalProof4FHE.LWE.GSWOneCircularDigitPanelBits

/-! # A digit estimate from the energy of actual bit tables -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitPanel
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)
open RowColumn (rate change Flat)
open NativeHints (Label restore)

open DigitSlice (maskAt draw)
open RowColumn (branch compressed)
open BitPlane (table)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "high" => NativeHints.upperPart k Finset.univ

variable (D : ViewObserver k) (c : Fin (count k)) (j : ℕ)

def Low (Z : Draw) (r : ℕ) : Prop :=
  ∀ X u, energy (board k D c j Z X u) ≤ (r:ℝ)

theorem table_bound (u : V) (Z : Draw) {r : ℕ}
    (h : Low k D c j Z r) {J : Type} [Fintype J] (a : (Ks) → J) (v : J → Obs) :
    (𝔼 s, |probe s (board k D c j Z (v (a s)) u s)|) ≤
      Real.sqrt (Fintype.card J * ((r:ℝ) / 2^N)) := by
  let b := fun i s ↦ probe s (board k D c j Z (v i) u s)
  have he (i : J) : (𝔼 s, b i s ^ 2) ≤ (r:ℝ) / 2^N := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
      Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (h (v i) u) (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine (CommonResponse.jensen _).trans ?_
  simpa only [sq_abs] using HintProfile.select a (fun i s ↦ b i s ^ 2) (fun _ _ ↦ sq_nonneg _) he

theorem model_bound (d : ℕ) (Z : Draw) {r : ℕ}
    (h : Low k D c j Z r) (y : RingK) :
    (𝔼 s, |probe s (fun x ↦ model k D c j d s (Z s) x y)|) ≤
      Real.sqrt (Fintype.card (BinaryAux.Image k d) * ((r:ℝ) / 2^N)) := by
  let g := fun (s : Ks) (X : Obs) ↦ 𝔼 u, probe s (board k D c j Z (X + (0,Pi.single c y)) u s)
  refine RowColumn.indexed (L := BinaryAux.Image k d) (BinaryAux.draw k d)
    (fun s ↦ probe s (fun x ↦ model k D c j d s (Z s) x y)) g ?_
    (BinaryAux.draw_short k d) ?_
  · intro a b
    have ht (u : V) := table_bound k D c j u Z h a (fun i ↦ b i + (0,Pi.single c y))
    dsimp [g] at *
    refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ ht u
  exact fun s ↦ recover k D c j d s Z y

theorem one (d : ℕ) (Z : Draw) {r : ℕ}
    {ε : ℝ} (hc : SourceRank.Close k d D ε) (h : Low k D c j Z r) (hn : 2*k ≤ N)
    (hr : (N+1)^d*r ≤ 2^(N-2*k)) :
    (𝔼 s, |layer k j (rate k D c s (Z s)) 0|) ≤ (ε + Half) + (ε + Half) := by
  apply difference
  intro y
  have ht (s : Ks) :
      |probe s (fun x ↦ randomize k D c j s (Z s) x y)| ≤
      ε + |probe s (fun x ↦ model k D c j d s (Z s) x y)| := by
    refine RowColumn.continuity k s _ _ fun x ↦ ?_
    unfold randomize model
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hc s _)
  refine (Finset.expect_le_expect (fun s _ ↦ ht s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl ((model_bound k D c j d Z h y).trans (RowColumn.cost k hn hr))

theorem common (Z : Draw) {r : ℕ}
    (h : Low k D c j Z r) (U : Obs) : Low k D c j (fun s ↦ Z s + U) r := by
  intro X u
  have he : board k D c j (fun s ↦ Z s + U) X u = board k D c j Z (X+U) u := by
    funext s x
    unfold board
    dsimp only
    rw [add_comm (Z s) U,← add_assoc]
  rw [he]
  exact h _ _

theorem layer_bound (Z : Draw) {ε : ℝ}
    (hc : SourceRank.Close k (dimension (atRoot k)) D ε) (h : Low k D c j Z (budget k))
    (hn : Pivotal.cost k ≤ N) (X : Obs) (y : RingK) :
    (𝔼 s, |layer k j (rate k D c s (Z s + X)) y|) ≤ (ε + Half) + (ε + Half) := by
  simp_rw [RowColumn.high k D c j _ _ y]
  obtain ⟨hs,hr⟩ := Pivotal.price_le k hn
  exact one k D c j _ _ hc (common k D c j _ (common k D c j _ h X) (0,Pi.single c y)) hs hr

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitPanel
