import FormalProof4FHE.LWE.GSWOneCircularPairRowsOrder

/-! # One bit per unordered pair in a single block of mask entries -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairRows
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

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k

local notation "Rows" => Finset (Fin (dimension k))

local notation "Pairs" => Fin (dimension k) → Fin (dimension k) → Bool

noncomputable def tile (D : offer) (U : Rows) (c : Col) (i p : I) (l : ℕ)
    (X : Obs) (w : Ks) (r : Pairs) (x : Ks) :=
  test k D (X + (rowMask p (-(paint k U r)),0) + change k c l (mix (U.erase i) x w) 0)

def bits (U : Rows) := U.card - 1 - Pivotal.cost k

def Local (D : offer) (U : Rows) (R : (Pairs → Ks → ℝ) → Prop) :=
  ∀ c i j b, Active k c i j b → i ∈ U → j ∈ U → ∀ l, b.val ≤ l → l < W →
    ∃ P : Rows, PanelBlock.Cover k i j P ∧
      ∀ p ∈ P, ∀ X w, R (tile k D U c i p l X w)

theorem board_eq (D : offer) (U : Rows) {c : Col} {i j : I} {b : Fin Wg}
    (h : Active k c i j b) (p : I) (l : ℕ) (X : Obs) (w : Ks) :
    board k D (order k U) c p (U.erase i) l X w =
      fun s ↦ tile k D U c i p l X w (flags k U c i s) := by
  funext s x
  simp only [PanelBlock.board,RowColumn.row,tile,factor k U h]

theorem empty (D : offer) (U : Rows) {c : Col} {i j : I} {b : Fin Wg}
    (h : Active k c i j b) (hu : ¬(i ∈ U ∧ j ∈ U)) (p : I) (l : ℕ) (X : Obs) (w : Ks) :
    energy (board k D (order k U) c p (U.erase i) l X w) ≤ 1 := by
  let F := board k D (order k U) c p (U.erase i) l X w
  let G : Unit → Ks → ℝ := fun _ ↦ F (fun _ ↦ false)
  have he : F = G ∘ (fun _ ↦ ()) := by
    funext s x
    simp only [F,G,Function.comp_apply,PanelBlock.board,RowColumn.row,blank k U h hu]
  change energy F ≤ 1
  rw [he]
  have ht (a : Unit) (x : Ks) : |G a x| ≤ 1 :=
    RowColumn.unit k D c l (row k p (prior k (order k U) c (U.erase i))) X
      (fun _ ↦ false) (mix (U.erase i) x w)
  simpa only [Fintype.card_unit,Nat.cast_one] using
    NativeDiagonal.energy_disclose G (fun _ ↦ ()) ht

theorem allows (D : offer) (U : Rows) (hu : Pivotal.cost k < U.card)
    {R : (Pairs → Ks → ℝ) → Prop} (h : Local k D U R)
    (hr : ∀ F, R F → (∀ r x, |F r x| ≤ 1) → ∀ (g : Ks → Pairs),
      energy (fun s ↦ F (g s)) ≤ (2:ℝ)^bits k U) :
    PanelBlock.Allows k D (order k U) := by
  intro c i j b ha l hl hw
  have hc : Pivotal.cost k ≤ (U.erase i).card := by
    by_cases hi : i ∈ U
    · rw [Finset.card_erase_of_mem hi]
      omega
    rw [Finset.erase_eq_of_notMem hi]
    exact hu.le
  by_cases hi : i ∈ U ∧ j ∈ U
  · obtain ⟨P,hP,hp⟩ := h c i j b ha hi.1 hi.2 l hl hw
    refine ⟨P,hP,fun p ht ↦ ⟨U.erase i,hc,fun X w ↦ ?_⟩⟩
    rw [board_eq k D U ha,PanelBlock.allowance,Finset.card_erase_of_mem hi.1]
    refine hr _ (hp p ht X w) ?_ (flags k U c i)
    intro r x
    unfold tile test
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  refine ⟨{i},Or.inr (Or.inl (Finset.mem_singleton_self _)),
    fun p _ ↦ ⟨U.erase i,hc,fun X w ↦ ?_⟩⟩
  exact (empty k D U ha hi p l X w).trans (one_le_pow₀ (by norm_num))

end

section

variable {A B C D : Type} {F : A → B → ℝ} {b : ℕ}

theorem pull (h : Random 1 b F) (u : C → A) (v : D → B) :
    Random 1 b (fun s x ↦ F (u s) (v x)) := by
  obtain ⟨J,hJ,μ,G,hp,hs,hg,he⟩ := h
  exact ⟨J,hJ,μ,fun i s x ↦ G i (u s) (v x),hp,hs,
    fun i ↦ (hg i).pull u v,fun _ _ ↦ he _ _⟩

end

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

local notation "Rows" => Finset (Fin (dimension k))

def Ranked (D : offer) (U : Rows) :=
  Local k D U (fun F ↦ (Matrix.of F).rank ≤ 2^bits k U)

def Interactive (D : offer) (U : Rows) :=
  Local k D U (Random 1 (bits k U))

theorem random (D : offer) (U : Rows) (hu : Pivotal.cost k < U.card)
    (h : Interactive k D U) : PanelBlock.Allows k D (order k U) :=
  allows k D U hu h fun _ hF _ g ↦ NativeDiagonal.random_energy (pull hF g id)

theorem rank (D : offer) (U : Rows) (hu : Pivotal.cost k < U.card)
    (h : Ranked k D U) : PanelBlock.Allows k D (order k U) := by
  apply allows k D U hu h
  intro F hF hb g
  refine (NativeDiagonal.energy_rank _ fun s x ↦ hb (g s) x).trans ?_
  have he := ((Matrix.of F).rank_submatrix_le g id).trans hF
  exact_mod_cast he

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)),
      Pivotal.cost i < U.card ∧ Interactive i (D i) U) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine PanelBlock.original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨U,hu,he⟩ := hi
  exact ⟨_,random i _ U hu he⟩

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)),
      Pivotal.cost i < U.card ∧ Ranked i (D i) U) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine PanelBlock.original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨U,hu,he⟩ := hi
  exact ⟨_,rank i _ U hu he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRows
