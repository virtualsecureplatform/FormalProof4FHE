import FormalProof4FHE.LWE.GSWOneCircularPairRowsSecurity

/-! # Separating one mask row after all relative words have been shared -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedRows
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
open NativeHints (address reference baseLevel expose)
open PanelBlock (board mix prior allowance)
open PairRows (paint tile)
open RowView (without)

/-! ## Shared words in the pivotal mask row -/

section

variable (k : ℕ)

local notation "Y" => Affine.Body k
local notation "T" => (@Finset.univ (Fin (dimension k)) _)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)

local notation "high" => NativeHints.upperPart k Finset.univ

local notation "Rows" => Finset (Fin (dimension k))

local notation "Pairs" => Fin (dimension k) → Fin (dimension k) → Bool

theorem visible (U : Rows) (b : Y) (c : Col) (h : ¬PanelBlock.internal k U c) :
    expose k U b c = b c := by
  refine NativeCarry.each k (P := fun d ↦ ¬PanelBlock.internal k U d →
      expose k U b d = b d) (fun i _ ↦ NativeHints.expose_public k U b i) ?_ c h
  rintro ⟨i,j⟩ a
  cases j using Fin.cases with
  | zero => exact fun _ ↦ NativeHints.expose_body k U b i a
  | succ j =>
    intro hn
    apply NativeHints.expose_other
    exact fun ht ↦ hn ⟨i,j,a,⟨rfl,ht.2.2.1,ht.2.2.2⟩,ht.1,ht.2.1⟩

theorem anchor (U : Rows) (r : Pairs) (i j : I) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    paint k U r (reference k i j) = if r (min i j) (max i j) then
      high (fun _ ↦ true) (reference k i j) else 0 := by
  have ht : min i j < max i j := min_lt_max.mpr hne
  have hm : min i j ∈ U ∧ max i j ∈ U := by
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨hi,hj⟩
    rw [min_eq_right h,max_eq_left h]
    exact ⟨hj,hi⟩
  have ha : Active k (reference k i j) (min i j) (max i j) (baseLevel k) := ⟨rfl,ht.ne,le_rfl⟩
  have hp : PanelBlock.internal k U (reference k i j) := ⟨_,_,_,ha,hm⟩
  simp only [PairRows.paint,hp,true_and,PairRows.choice k r ha,
    min_eq_left ht.le,max_eq_right ht.le]

theorem invisible (U : Rows) (r : Pairs) :
    expose k U (paint k U r) = 0 := by
  funext c
  rw [Pi.zero_apply]
  by_cases h : PanelBlock.internal k U c
  · obtain ⟨i,j,b,ha,hi,hj⟩ := h
    have hr : NativeHints.relevant k U (i,j,b) := ⟨hi,hj,ha.2⟩
    have hp : paint k U r c = if r (min i j) (max i j) then high (fun _ ↦ true) c else 0 := by
      have ht : PanelBlock.internal k U c := ⟨i,j,b,ha,hi,hj⟩
      simp only [PairRows.paint,ht,true_and,PairRows.choice k r ha]
    unfold NativeHints.expose
    have he : address k c = some (i,j,b) := ha.1 ▸ NativeHints.address_pair k i j b
    simp only [he,ite_eq_left hr,hp]
    split
    · split
      · exact NativeHints.upper_scaled k T _ _
      exact mul_zero _
    rw [anchor k U r i j hi hj ha.2.1]
    split
    · rw [ha.1,NativeHints.upper_ratio k T _ i j b (Finset.mem_univ _) (Finset.mem_univ _)
        ha.2.1 ha.2.2,sub_self]
    rw [mul_zero,sub_zero]
  rw [visible k U _ c h,PairRows.paint,ite_eq_right (fun ht ↦ h ht.1)]

theorem preserved (U : Rows) (r : Pairs) (b : Y) :
    expose k U (b - paint k U r) = expose k U b := by
  have h := NativeHints.expose_add k U (b - paint k U r) (paint k U r)
  rw [sub_add_cancel,invisible,add_zero] at h
  exact h.symm

end

/-! ## Separating one chosen row from the remaining block -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)

local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Rows" => Finset (Fin (dimension k))

local notation "Pairs" => Fin (dimension k) → Fin (dimension k) → Bool

def Common (U : Rows) (p : I) (X Z : Obs) :=
  Z.2 = X.2 ∧ expose k U (Z.1 p) = expose k U (X.1 p) ∧
    ∀ j d, j ≠ p → (j ∉ U ∨ ¬PanelBlock.internal k U d) → Z.1 j d = X.1 j d

def Fits (D : offer) (U : Rows) (p : I) (R : (Y → Mask → ℝ) → Prop) :=
  ∀ X, ∃ F, R F ∧ ∀ Z, Common k U p X Z → test k D Z = F (Z.1 p) (without k p Z.1)

def Covers (D : offer) (U : Rows) (R : (Y → Mask → ℝ) → Prop) :=
  ∀ i ∈ U, ∃ P : Rows, (RowChoices.number k ≤ P.card ∨ i ∈ P) ∧
    ∀ p ∈ P, p ∉ U.erase i ∧ Fits k D U p R

variable (U : Finset (Fin (dimension k))) (c : Fin (count k)) (i p : Fin (dimension k))
  (l : ℕ) (X : HelperEntropy.Observation k) (w : Bits (dimension k))

def right (x : Ks) := X + change k c l (mix (U.erase i) x w) 0

noncomputable def view (r : Pairs) (x : Ks) :=
  right k U c i l X w x + (rowMask p (-(paint k U r)),0)

theorem same_row (x : Ks) (j : I) (hj : j ∉ U.erase i) :
    (right k U c i l X w x).1 j = (right k U c i l X w w).1 j := by
  funext d
  change X.1 j d + (Pi.single c ((2:RingK)^l * binaryEmbed (mix (U.erase i) x w) j) : Y) d =
    X.1 j d + (Pi.single c ((2:RingK)^l * binaryEmbed (mix (U.erase i) w w) j) : Y) d
  simp [binaryEmbed,PanelBlock.mix,hj]

theorem chosen (hp : p ∉ U.erase i) (r : Pairs) (x : Ks) :
    (view k U c i p l X w r x).1 p =
      (right k U c i l X w w).1 p - paint k U r := by
  rw [← same_row k U c i l X w x p hp]
  funext d
  change (right k U c i l X w x).1 p d + (Pi.single p (-(paint k U r d)) : V) p = _
  simp [sub_eq_add_neg]

theorem other (r : Pairs) (x : Ks) (j : I) (hj : j ≠ p) :
    (view k U c i p l X w r x).1 j = (right k U c i l X w x).1 j := by
  funext d
  change (right k U c i l X w x).1 j d + (Pi.single p (-(paint k U r d)) : V) j = _
  simp [Pi.single_eq_of_ne hj]

theorem agrees (hc : PanelBlock.internal k U c) (hp : p ∉ U.erase i) (r : Pairs) (x : Ks) :
    Common k U p (right k U c i l X w w) (view k U c i p l X w r x) := by
  refine ⟨by simp [view,right,RowColumn.change,addAt],?_,?_⟩
  · rw [chosen k U c i p l X w hp,preserved]
  intro j d hj hd
  rw [other k U c i p l X w r x j hj]
  rcases hd with he|he
  · rw [same_row k U c i l X w x j (fun h ↦ he (Finset.mem_erase.mp h).2)]
  have hn : d ≠ c := fun h ↦ he (h.symm ▸ hc)
  change X.1 j d + (Pi.single c ((2:RingK)^l * binaryEmbed (mix (U.erase i) x w) j) : Y) d =
    X.1 j d + (Pi.single c ((2:RingK)^l * binaryEmbed (mix (U.erase i) w w) j) : Y) d
  simp [Pi.single_eq_of_ne hn]

theorem split {D : offer} {R : (Y → Mask → ℝ) → Prop}
    (hc : PanelBlock.internal k U c) (hp : p ∉ U.erase i) (h : Fits k D U p R) :
    ∃ (F : Y → Mask → ℝ) (u : Pairs → Y) (v : Ks → Mask),
      R F ∧ tile k D U c i p l X w = fun r x ↦ F (u r) (v x) := by
  obtain ⟨F,hF,he⟩ := h (right k U c i l X w w)
  refine ⟨F,fun r ↦ (right k U c i l X w w).1 p - paint k U r,
    fun x ↦ without k p (right k U c i l X w x).1,hF,?_⟩
  funext r x
  have ht : tile k D U c i p l X w r x = test k D (view k U c i p l X w r x) := by
    unfold tile view right
    rw [add_right_comm]
  rw [ht,he _ (agrees k U c i p l X w hc hp r x),chosen k U c i p l X w hp]
  refine congrArg (F _) ?_
  ext j d
  simp only [RowView.without,Matrix.of_apply]
  split
  · rfl
  rename_i hj
  rw [other k U c i p l X w r x j hj]

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedRows
