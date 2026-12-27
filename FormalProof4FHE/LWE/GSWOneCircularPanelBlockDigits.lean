import FormalProof4FHE.LWE.GSWOneCircularPanelBlockRestriction

/-! # Changing the eligible rows and coordinates between digits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelBlock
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

/-! ## Choosing a block independently at each row and digit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "RingK" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "D₀" => dimension (atRoot k)

local notation "Rows" => Finset (Fin (dimension k))

def Cover (i j : I) (P : Rows) :=
  RowChoices.number k ≤ P.card ∨ i ∈ P ∨ j ∈ P

def Local (D : offer) (σ : Order) (R : ℕ → (Sq) → Prop) :=
  ∀ c i j b, Active k c i j b → ∀ l, b.val ≤ l → l < W →
    ∃ P : Rows, Cover k i j P ∧ ∀ p ∈ P, ∃ U : Rows, Pivotal.cost k ≤ U.card ∧
      ∀ X w, R (allowance k U) (board k D σ c p U l X w)

def Allows (D : offer) (σ : Order) :=
  Local k D σ (fun a F ↦ energy F ≤ (2:ℝ)^a)

/-- Skip the entire line when the current product is zero. -/
noncomputable def marked (D : offer) (Z : Obs) (σ : Order) (c : Col) (s : Ks)
    (y : RingK) : ℝ :=
  if high s c = 0 then 0 else price k D Z (fun t ↦ earlier k σ c t + Pi.single c y) s

theorem zero (D : offer) (Z : Obs) (σ : Order) (c : Col) (s : Ks) (l : ℕ) (y : RingK)
    (h : high s c = 0) : layer k l (marked k D Z σ c s) y = 0 := by
  simp [DigitSlice.layer,DigitSlice.avg,marked,h]

theorem unit (D : offer) (Z : Obs) (σ : Order) (c : Col) (s : Ks) (l : ℕ) (y : RingK) :
    |layer k l (marked k D Z σ c s) y| ≤ 1 := by
  by_cases h : high s c = 0
  · simp [zero k D Z σ c s l y h]
  rw [DigitSlice.layer,DigitSlice.avg,DigitSlice.avg,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
  simp only [marked,ite_eq_right h]
  exact RowChoices.unit k D Z _ _ s

theorem select (g : Ks → ℝ) (hg : ∀ s, 0 ≤ g s) (hu : ∀ s, g s ≤ 1)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b)
    (hz : ∀ s, high s c = 0 → g s = 0)
    {P : Rows} (hp : Cover k i j P)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : ∀ p ∈ P, (𝔼 s, if s p then g s else 0) ≤ δ) :
    (𝔼 s, g s) ≤ (1/2:ℝ)^RowChoices.number k + N * δ := by
  rcases hp with hp|he
  · refine (RowChoices.select k P g hg hu hr).trans (add_le_add ?_ ?_)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using P.card_le_univ)) hd
  obtain ⟨p,hp,hi⟩ : ∃ p ∈ P, p = i ∨ p = j := by
    rcases he with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    exact ⟨_,h,Or.inr rfl⟩
  have heq (s : Ks) : g s = if s p then g s else 0 := by
    by_cases h : high s c = 0
    · simp [hz _ h]
    simp [(Pivotal.present k ha hi s h).1]
  refine (Finset.expect_le_expect (fun s _ ↦ (heq s).le)).trans ((hr p hp).trans ?_)
  refine (le_mul_of_one_le_left hd ?_).trans (le_add_of_nonneg_left (by positivity))
  exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)

theorem digit (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ) (hn : Pivotal.cost k ≤ N)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b)
    (l : ℕ) (hl : b.val ≤ l) (hw : l < W) (y : RingK) :
    (𝔼 s, |layer k l (marked k D Z σ c s) y|) ≤ RowChoices.charge k ε := by
  obtain ⟨P,hP,hp⟩ := h c i j b ha l hl hw
  obtain ⟨hs,hr⟩ := Pivotal.price_le k hn
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
  unfold RowChoices.charge
  refine select k _ (fun _ ↦ abs_nonneg _) (fun s ↦ unit k D Z σ c s l y) ha
    (fun s h0 ↦ by rw [zero k D Z σ c s l y h0,abs_zero]) hP (by unfold bill; positivity) ?_
  intro p h₁
  obtain ⟨U,hu,ht⟩ := hp p h₁
  let B := displaced k σ c p U
  have hf := flat k D σ c p U hu l ht
  have he : (𝔼 s, |layer k l (rate k D c s (B s + Z)) y|) ≤ (ε + Half) + (ε + Half) := by
    simp_rw [RowColumn.high k D c l _ _ y]
    exact RowColumn.one k D₀ D c l _ hc (RowColumn.common k D c l _ (RowColumn.common k D c l _
      hf Z) (0,Pi.single c y)) hs hr
  have hb : (ε + Half) + (ε + Half) ≤ bill k ε := by
    refine le_mul_of_one_le_left (by positivity) ?_
    exact_mod_cast (Nat.zero_le l).trans_lt hw
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) (he.trans
    (hb.trans (le_add_of_nonneg_right (by unfold bill; positivity))))
  split
  · rename_i hsp
    by_cases hz : high s c = 0
    · rw [zero k D Z σ c s l y hz,abs_zero]
      exact abs_nonneg _
    have heq : marked k D Z σ c s = rate k D c s (B s + Z) := by
      funext v
      rw [marked,ite_eq_right hz,show B = displaced k σ c p U from rfl,
        restored k D σ c p U s hsp Z v]
    rw [heq]
  exact abs_nonneg _

end

/-! ## Accumulating the estimates for the individual digits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "RingK" => ZMod (modulus k)
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "M" => count k
local notation "W" => width k

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "D₀" => dimension (atRoot k)

open RowChoices (charge charge_nn)

theorem average_line (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ) (hn : Pivotal.cost k ≤ N)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) (y : RingK) :
    (𝔼 s, |marked k D Z σ c s y - avg k b.val (marked k D Z σ c s) y|) ≤ W * charge k ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
  simp_rw [DigitSlice.telescope k _ _ (b.isLt.le : b.val ≤ W)]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun l hl ↦ digit k D Z σ hc h hn ha l
    (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2 y)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (charge_nn k hε)

noncomputable def fee (ε : ℝ) := W * charge k ε + W * charge k ε

theorem effect (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ) (hn : Pivotal.cost k ≤ N)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) :
    (𝔼 s, |price k D Z (fun x ↦ earlier k σ c x + Pi.single c (high x c)) s -
      price k D Z (earlier k σ c) s|) ≤ fee k ε := by
  have hm := average_line k D Z σ hc h hn ha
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

theorem increment (D : offer) (Z : Obs) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ)
    (hn : Pivotal.cost k ≤ N) (a : Col) :
    |mass k σ D Z (a.val+1) - mass k σ D Z a.val| ≤ fee k ε := by
  rw [Pivotal.mass,Pivotal.mass,Pivotal.step,← Finset.expect_sub_distrib]
  rcases Pivotal.support k (σ a) with he|⟨i,j,b,ha⟩
  · simp only [earlier,σ.symm_apply_apply,he,Pi.single_zero,add_zero,sub_self,
      Finset.expect_const Finset.univ_nonempty,abs_zero]
    have hε := charge_nn k ((abs_nonneg _).trans (hc (fun _ ↦ false) 0))
    unfold fee
    positivity
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [earlier,σ.symm_apply_apply] using effect k D Z σ hc h hn ha

theorem finite (D : offer) (σ : Order) {ε : ℝ}
    (hc : SourceRank.Close k D₀ D ε) (h : Allows k D σ)
    (hn : Pivotal.cost k ≤ N) :
    internalGap k T D ≤ M * fee k ε := by
  have ha : ∀ a ≤ M, |mass k σ D (origin k) a - mass k σ D (origin k) 0| ≤
      (a:ℝ) * fee k ε := by
    intro a hu
    induction a with
    | zero => simp
    | succ a ih =>
      refine (abs_sub_le _ (mass k σ D (origin k) a) _).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
      have ht := increment k D (origin k) σ hc h hn ⟨a,hu⟩
      exact add_le_add ht (ih (Nat.le_of_succ_le hu))
  have he := ha M le_rfl
  have h0 (s : Ks) : observeBody k D s (body k T s) = price k D (origin k) 0 s := by
    simpa only [Pi.zero_apply,add_zero] using Pivotal.fixed k D s 0
  rw [Pivotal.mass,Pivotal.mass,Pivotal.first,Pivotal.last] at he
  simp only [internalGap,Finset.expect_sub_distrib,h0,Pivotal.fixed k D _ (high)]
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.PanelBlock
