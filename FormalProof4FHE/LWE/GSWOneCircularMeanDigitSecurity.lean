import FormalProof4FHE.LWE.GSWOneCircularMeanDigitLaw

/-! # Security from averaged local coefficient estimates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MeanDigit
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

open PairRows (order)
open LocalPanels (reserve free matrix)
open NativeHints (expose)
open PanelBlock (internal)

open DigitPanel (randomize)
open LocalPanels (displaced)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (abs_mean)

open LocalAverage (localMean mean)
open DigitPanel (probe_mean)

/-! ## Summing the averaged digit bounds -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "RingK" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "M" => count k
local notation "W" => width k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))
local notation "high" => NativeHints.upperPart k Finset.univ

local notation "offer" => ViewObserver k

def Budget (D : offer) (σ : Order) (ε : ℝ) :=
  ∀ c i j b, Active k c i j b → ∀ l, b.val ≤ l → l < W → ∀ y,
    (𝔼 s, |layer k l (marked k D (origin k) σ c s) y|) ≤
      (ε + Half) + (ε + Half)

def Allows (d : ℕ) (D : offer) (σ : Order) (δ : ℝ) :=
  ∀ c i j b, Active k c i j b → ∀ l, b.val ≤ l → l < W →
    ∃ U : Rows, reserve k d ≤ U.card ∧ Test k U D σ c l d δ

theorem priced {d : ℕ} {D : offer} {σ : Order} {ε δ : ℝ}
    (hc : SourceRank.Close k d D ε) (h : Allows k d D σ δ) : Budget k D σ (ε + δ) := by
  intro c i j b ha l hl hw y
  obtain ⟨U,hu,ht⟩ := h c i j b ha l hl hw
  exact digit k U D σ c l hu hc ht y

theorem average_line (D : offer) (σ : Order) {ε : ℝ}
    (hε : 0 ≤ ε) (h : Budget k D σ ε)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) (y : RingK) :
    (𝔼 s, |marked k D (origin k) σ c s y - avg k b.val (marked k D (origin k) σ c s) y|) ≤ bill k ε := by
  simp_rw [DigitSlice.telescope k _ _ (b.isLt.le : b.val ≤ W)]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun l hl ↦ h c i j b ha l
    (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2 y)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem effect (D : offer) (σ : Order) {ε : ℝ}
    (hε : 0 ≤ ε) (h : Budget k D σ ε)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) :
    (𝔼 s, |price k D (origin k) (fun x ↦ earlier k σ c x + Pi.single c (high x c)) s -
      price k D (origin k) (earlier k σ c) s|) ≤ (bill k ε + bill k ε) := by
  have hm := average_line k D σ hε h ha
  refine le_trans ?_ (add_le_add (hm (2^b.val*(-1))) (hm 0))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  by_cases hz : high s c = 0
  · simp only [RowColumn.price,hz,Pi.single_zero,add_zero,sub_self,abs_zero]
    positivity
  have hx := (Pivotal.present k ha (Or.inl rfl) s hz).2
  have hp := DigitSlice.periodic k b.val (marked k D (origin k) σ c s) 0 (-1)
  rw [zero_add] at hp
  rw [hp,abs_sub_comm (marked k D (origin k) σ c s 0)]
  refine le_trans ?_ (abs_sub_le _ _ _)
  simp only [marked,ite_eq_right hz,RowColumn.price,Pi.single_zero,add_zero]
  rw [hx]

theorem increment (D : offer) (σ : Order) {ε : ℝ}
    (hε : 0 ≤ ε) (h : Budget k D σ ε)
    (a : Col) :
    |mass k σ D (origin k) (a.val+1) - mass k σ D (origin k) a.val| ≤ (bill k ε + bill k ε) := by
  rw [Pivotal.mass,Pivotal.mass,Pivotal.step,← Finset.expect_sub_distrib]
  rcases Pivotal.support k (σ a) with he|⟨i,j,b,ha⟩
  · simp only [earlier,σ.symm_apply_apply,he,Pi.single_zero,add_zero,sub_self,
      Finset.expect_const Finset.univ_nonempty,abs_zero]
    unfold bill
    positivity
  refine (Finset.abs_expect_le _ _).trans ?_
  simpa only [earlier,σ.symm_apply_apply] using effect k D σ hε h ha

theorem finite (D : offer) (σ : Order) {ε : ℝ}
    (hε : 0 ≤ ε) (h : Budget k D σ ε) :
    internalGap k all D ≤ M * (bill k ε + bill k ε) := by
  have ha : ∀ a ≤ M, |mass k σ D (origin k) a - mass k σ D (origin k) 0| ≤
      (a:ℝ) * (bill k ε + bill k ε) := by
    intro a hu
    induction a with
    | zero => simp
    | succ a ih =>
      refine (abs_sub_le _ (mass k σ D (origin k) a) _).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((a:ℝ)*_)]
      have ht := increment k D σ hε h ⟨a,hu⟩
      exact add_le_add ht (ih (Nat.le_of_succ_le hu))
  have he := ha M le_rfl
  have h0 (s : Ks) : observeBody k D s (body k all s) = price k D (origin k) 0 s := by
    simpa only [Pi.zero_apply,add_zero] using Pivotal.fixed k D s 0
  rw [Pivotal.mass,Pivotal.mass,Pivotal.first,Pivotal.last] at he
  simp only [internalGap,Finset.expect_sub_distrib,h0,Pivotal.fixed k D _ (high)]
  exact he

end

/-! ## From averaged coefficient estimates to fresh-key security -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

open PrecisionGates (twoWidths twoWidths_fits)

def Eligible (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∃ σ, Allows i (d (atRoot i)) (D i) σ (δ i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (h : Eligible d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,h⟩ := h
  have ht : ∀ᶠ i in atTop, NativeHints.reserve i ≤
      (Finset.univ : Finset (Fin (dimension i))).card :=
    RelativeMask.all.mono fun i hi ↦ RelativeMask.reserve_le i _ hi
  have hh := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl
  rw [NativeHints.iff_internal hh P D hD (fun _ ↦ Finset.univ) ht]
  obtain ⟨ε,he,ha⟩ := BinaryAux.transfer d hd hl P
  refine negligible_of_eventuallyLE ?_ (Pivotal.loss_small (negligible_ofReal_add he hδ))
  filter_upwards [ha,h] with i hi hb
  obtain ⟨hp,σ,hs⟩ := hb
  have hc := hi _ (hD i)
  have hn : 0 ≤ ε i := (abs_nonneg _).trans (hc (fun _ ↦ false) 0)
  exact ENNReal.ofReal_le_ofReal (finite i (D i) σ (add_nonneg hn hp) (priced i hc hs))

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MeanDigit
