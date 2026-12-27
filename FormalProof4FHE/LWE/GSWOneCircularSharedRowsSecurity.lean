import FormalProof4FHE.LWE.GSWOneCircularSharedRowsView

/-! # Fresh GSW security on a sublinear block with shared relative words -/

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

/-! ## Security with shared relative mask words -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

local notation "Rows" => Finset (Fin (dimension k))

local notation "Pairs" => Fin (dimension k) → Fin (dimension k) → Bool

theorem transport (D : offer) (U : Rows)
    {R : (Y → Mask → ℝ) → Prop} {Q : (Pairs → Ks → ℝ) → Prop}
    (h : Covers k D U R) (hq : ∀ F, R F → ∀ (u : Pairs → Y) (v : Ks → Mask),
        Q (fun r x ↦ F (u r) (v x))) : PairRows.Local k D U Q := by
  intro c i j b hc hi hj l _ _
  obtain ⟨P,hP,hp⟩ := h i hi
  refine ⟨P,hP.imp_right Or.inl,fun p ht X w ↦ ?_⟩
  obtain ⟨he,hf⟩ := hp p ht
  obtain ⟨F,u,v,hF,ha⟩ := split k U c i p l X w ⟨i,j,b,hc,hi,hj⟩ he hf
  rw [ha]
  exact hq F hF u v

def Interactive (D : offer) (U : Rows) :=
  Covers k D U (Random 1 (PairRows.bits k U))

def Ranked (D : offer) (U : Rows) :=
  Covers k D U (fun F ↦ (Matrix.of F).rank ≤ 2^PairRows.bits k U)

def Encoded (D : offer) (U : Rows) :=
  Covers k D U (fun F ↦ ∃ (e : Y → Bits (PairRows.bits k U))
    (g : Bits (PairRows.bits k U) → Mask → ℝ), F = fun y A ↦ g (e y) A)

theorem encoded_rank {D : offer} (U : Rows) (h : Encoded k D U) : Ranked k D U := by
  intro i hi
  obtain ⟨P,hP,hp⟩ := h i hi
  refine ⟨P,hP,fun p ht ↦ ⟨(hp p ht).1,fun X ↦ ?_⟩⟩
  obtain ⟨F,⟨e,g,rfl⟩,hf⟩ := (hp p ht).2 X
  refine ⟨fun y A ↦ g (e y) A,?_,hf⟩
  simpa [Bits,Fintype.card_fun] using RowView.encode_rank e g

theorem protocol (D : offer) (U : Rows) (h : Interactive k D U) : PairRows.Interactive k D U :=
  transport k D U h fun _ hF ↦ PairRows.pull hF

theorem rank (D : offer) (U : Rows) (h : Ranked k D U) : PairRows.Ranked k D U :=
  transport k D U h fun F hF u v ↦ ((Matrix.of F).rank_submatrix_le u v).trans hF

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)),
      Pivotal.cost i < U.card ∧ Interactive i (D i) U) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine PairRows.interactive hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨U,hu,he⟩ := hi
  exact ⟨U,hu,protocol i _ U he⟩

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)),
      Pivotal.cost i < U.card ∧ Ranked i (D i) U) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine PairRows.by_rank hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨U,hu,he⟩ := hi
  exact ⟨U,hu,rank i _ U he⟩

theorem encoded (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ U : Finset (Fin (dimension i)),
      Pivotal.cost i < U.card ∧ Encoded i (D i) U) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine by_rank hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨U,hu,he⟩ := hi
  exact ⟨U,hu,encoded_rank i U he⟩

end

/-! ## A sublinear block and a separate allowance for each of its exterior rows -/

section

def size (k : ℕ) := 2 * Pivotal.cost k + 1

theorem fraction (a : ℕ) : ∀ᶠ i in atTop, a * size i ≤ dimension i := by
  filter_upwards [Pivotal.full_rate (a*3),eventually_ge_atTop 1] with i hi hk
  have h : 1 ≤ Pivotal.cost i := by unfold Pivotal.cost; omega
  rw [Nat.mul_assoc] at hi
  exact (Nat.mul_le_mul_left _ (by unfold size; omega : size i ≤ 3 * Pivotal.cost i)).trans hi

theorem available : ∀ᶠ i in atTop, ∃ U P : Finset (Fin (dimension i)),
    U.card = size i ∧ P.card = RowChoices.number i ∧ Disjoint P U := by
  filter_upwards [fraction 2] with i hi
  have h : 2 * RowChoices.number i ≤ dimension i := by
    rw [RowChoices.number,reach,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hg : Nat.log 2 (logWidth i) ≤ logWidth i := Nat.log_le_self _ _
    refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul (log_fit i) (hg.trans (log_fit i))).trans ?_)
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht : size i ≤ (Finset.univ : Finset (Fin (dimension i))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨U,_,hu⟩ := Finset.exists_subset_card_eq ht
  have hg : RowChoices.number i ≤ (Uᶜ : Finset (Fin (dimension i))).card := by
    rw [Finset.card_compl,Fintype.card_fin,hu]
    omega
  obtain ⟨P,hp,he⟩ := Finset.exists_subset_card_eq hg
  exact ⟨U,P,hu,he,Finset.disjoint_left.mpr fun _ ha ↦ Finset.mem_compl.mp (hp ha)⟩

def Limited (k : ℕ) (D : ViewObserver k) :=
  ∃ U P : Finset (Fin (dimension k)), U.card = size k ∧ RowChoices.number k ≤ P.card ∧
    Disjoint P U ∧ ∀ p ∈ P, Fits k D U p (Random 1 (Pivotal.cost k))

theorem limited (k : ℕ) (D : ViewObserver k) (h : Limited k D) :
    ∃ U : Finset (Fin (dimension k)), Pivotal.cost k < U.card ∧ Interactive k D U := by
  obtain ⟨U,P,hu,hp,hd,hf⟩ := h
  have he : PairRows.bits k U = Pivotal.cost k := by rw [PairRows.bits,hu,size]; omega
  refine ⟨U,by rw [hu,size]; omega,?_⟩
  intro i _
  refine ⟨P,Or.inl hp,fun p ht ↦ ⟨?_,?_⟩⟩
  · exact fun ha ↦ Finset.disjoint_left.mp hd ht (Finset.mem_erase.mp ha).2
  rw [he]
  exact hf p ht

theorem family (hl : Hard dimension) :
    Operational.Reusable fresh ∧
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      (∀ᶠ i in atTop, Limited i (D i)) → DigitSlice.Secure fresh D := by
  refine ⟨Operational.native_correct,fun P D hd he ↦ ?_⟩
  exact interactive hl P D hd (he.mono fun i hi ↦ limited i _ hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedRows
