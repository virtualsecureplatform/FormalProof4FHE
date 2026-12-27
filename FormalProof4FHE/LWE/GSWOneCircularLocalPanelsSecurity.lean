import FormalProof4FHE.LWE.GSWOneCircularLocalPanelsDisplaced

/-! # Actual bits against local response translations -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalPanels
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

open DigitPanel (entry board)
open PanelBlock (prior outside mix cut allowance marked)
open RowChoices (charge charge_nn)

/-! ## Accumulating local estimates with the dimension of the LWE assumption -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "M" => count k
local notation "W" => width k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "Rows" => Finset (Fin (dimension k))
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))
local notation "high" => NativeHints.upperPart k Finset.univ

local notation "offer" => ViewObserver k

def Local (d : ℕ) (D : offer) (σ : Order) (R : ℕ → (Sq) → Prop) :=
  ∀ c i j b, Active k c i j b → ∀ l, b.val ≤ l → l < W →
    ∃ U : Rows, reserve k d ≤ U.card ∧
      ∀ X u w, R (free k d U) (matrix k D σ c U l X u w)

def Allows (d : ℕ) (D : offer) (σ : Order) :=
  Local k d D σ (fun a F ↦ energy F ≤ (2:ℝ)^a)

theorem digit {d : ℕ} (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k d D σ)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b)
    (l : ℕ) (hl : b.val ≤ l) (hw : l < W) (y : RingK) :
    (𝔼 s, |layer k l (marked k D Z σ c s) y|) ≤ (ε + Half) + (ε + Half) := by
  obtain ⟨U,hu,ht⟩ := h c i j b ha l hl hw
  obtain ⟨hs,hr⟩ := price_le k d (hu.trans (by simpa using U.card_le_univ))
  let B := displaced k σ c U
  have hf := low k d D σ c U hu l ht
  have he : (𝔼 s, |layer k l (rate k D c s (B s + Z)) y|) ≤ (ε + Half) + (ε + Half) := by
    simp_rw [RowColumn.high k D c l _ _ y]
    exact DigitPanel.one k D c l d _ hc (DigitPanel.common k D c l _ (DigitPanel.common k D c l _
      hf Z) (0,Pi.single c y)) hs hr
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) he
  by_cases hz : high s c = 0
  · rw [PanelBlock.zero k D Z σ c s l y hz,abs_zero]
    exact abs_nonneg _
  have heq : marked k D Z σ c s = rate k D c s (B s + Z) := by
    funext v
    rw [marked,ite_eq_right hz,show B = displaced k σ c U from rfl,
      restored k D σ c U s Z v]
  rw [heq]

theorem average_line {d : ℕ} (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k d D σ)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) (y : RingK) :
    (𝔼 s, |marked k D Z σ c s y - avg k b.val (marked k D Z σ c s) y|) ≤ bill k ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
  simp_rw [DigitSlice.telescope k _ _ (b.isLt.le : b.val ≤ W)]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun l hl ↦ digit k D Z σ hc h ha l
    (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2 y)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem effect {d : ℕ} (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k d D σ)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) :
    (𝔼 s, |price k D Z (fun x ↦ earlier k σ c x + Pi.single c (high x c)) s -
      price k D Z (earlier k σ c) s|) ≤ (bill k ε + bill k ε) := by
  have hm := average_line k D Z σ hc h ha
  refine le_trans ?_ (add_le_add (hm (2^b.val*(-1))) (hm 0))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  by_cases hz : high s c = 0
  · simp only [RowColumn.price,hz,Pi.single_zero,add_zero,sub_self,abs_zero]
    positivity
  have hx := (Pivotal.present k ha (Or.inl rfl) s hz).2
  have hp := DigitSlice.periodic k b.val (marked k D Z σ c s) 0 (-1)
  rw [zero_add] at hp
  rw [hp,abs_sub_comm (marked k D Z σ c s 0)]
  refine le_trans ?_ (abs_sub_le _ _ _)
  simp only [marked,ite_eq_right hz,RowColumn.price,Pi.single_zero,add_zero]
  rw [hx]

theorem increment {d : ℕ} (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k d D σ)
    (a : Col) :
    |mass k σ D Z (a.val+1) - mass k σ D Z a.val| ≤ (bill k ε + bill k ε) := by
  rw [Pivotal.mass,Pivotal.mass,Pivotal.step,← Finset.expect_sub_distrib]
  rcases Pivotal.support k (σ a) with he|⟨i,j,b,ha⟩
  · simp only [earlier,σ.symm_apply_apply,he,Pi.single_zero,add_zero,sub_self,
      Finset.expect_const Finset.univ_nonempty,abs_zero]
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
    unfold bill
    positivity
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [earlier,σ.symm_apply_apply] using effect k D Z σ hc h ha

theorem finite {d : ℕ} (D : offer) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k d D σ) :
    internalGap k all D ≤ M * (bill k ε + bill k ε) := by
  have ha : ∀ a ≤ M, |mass k σ D (origin k) a - mass k σ D (origin k) 0| ≤
      (a:ℝ) * (bill k ε + bill k ε) := by
    intro a hu
    induction a with
    | zero => simp
    | succ a ih =>
      refine (abs_sub_le _ (mass k σ D (origin k) a) _).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
      have ht := increment k D (origin k) σ hc h ⟨a,hu⟩
      exact add_le_add ht (ih (Nat.le_of_succ_le hu))
  have he := ha M le_rfl
  have h0 (s : Ks) : observeBody k D s (body k all s) = price k D (origin k) 0 s := by
    simpa only [Pi.zero_apply,add_zero] using Pivotal.fixed k D s 0
  rw [Pivotal.mass,Pivotal.mass,Pivotal.first,Pivotal.last] at he
  simp only [internalGap,Finset.expect_sub_distrib,h0,Pivotal.fixed k D _ (high)]
  exact he

end

/-! ## Bounds via rank and interactive communication -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Col" => Fin (count k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))

local notation "offer" => ViewObserver k

def Ranked (d : ℕ) (D : offer) (σ : Order) :=
  Local k d D σ (fun a F ↦ (Matrix.of F).rank ≤ 2^a)

def Interactive (d : ℕ) (D : offer) (σ : Order) :=
  Local k d D σ (Random 1)

theorem unit (D : offer) (σ : Order) (c : Col) (U : Rows) (l : ℕ) (X : Obs)
    (u : V) (w s x : Ks) : |matrix k D σ c U l X u w s x| ≤ 1 := by
  unfold matrix entry test
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one

theorem rank {d : ℕ} (D : offer) (σ : Order) (h : Ranked k d D σ) : Allows k d D σ := by
  intro c i j b ha l hl hw
  obtain ⟨U,hu,hF⟩ := h c i j b ha l hl hw
  refine ⟨U,hu,fun X u w ↦ ?_⟩
  refine (NativeDiagonal.energy_rank _ (unit k D σ c U l X u w)).trans ?_
  exact_mod_cast hF X u w

theorem random {d : ℕ} (D : offer) (σ : Order) (h : Interactive k d D σ) : Allows k d D σ := by
  intro c i j b ha l hl hw
  obtain ⟨U,hu,hF⟩ := h c i j b ha l hl hw
  exact ⟨U,hu,fun X u w ↦ NativeDiagonal.random_energy (hF X u w)⟩

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

variable (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
include hd hl

theorem original (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ σ, Allows i (d (atRoot i)) (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have ht : ∀ᶠ i in atTop, NativeHints.reserve i ≤
      (Finset.univ : Finset (Fin (dimension i))).card :=
    RelativeMask.all.mono fun i hi ↦ RelativeMask.reserve_le i _ hi
  have hh := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl
  rw [NativeHints.iff_internal hh P D hD (fun _ ↦ Finset.univ) ht]
  obtain ⟨ε,he,ha⟩ := BinaryAux.transfer d hd hl P
  refine negligible_of_eventuallyLE ?_ (Pivotal.loss_small he)
  filter_upwards [ha,h] with i hi hb
  obtain ⟨σ,hs⟩ := hb
  exact ENNReal.ofReal_le_ofReal (finite i (D i) σ (hi _ (hD i)) hs)

theorem by_rank (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ σ, Ranked i (d (atRoot i)) (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original d hd hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,rank i _ σ hσ⟩

theorem interactive (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ σ, Interactive i (d (atRoot i)) (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original d hd hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,random i _ σ hσ⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalPanels
