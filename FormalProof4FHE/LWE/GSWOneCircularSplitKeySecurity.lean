import FormalProof4FHE.LWE.GSWOneCircularSplitKeyShared

/-! # Fresh GSW with disjoint private key data -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitKey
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

/-! ## An observer criterion involving only columns internal to one block -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Rows" => Finset (Fin (dimension k))

local notation "offer" => ViewObserver k

theorem empty (D : offer) (T : Rows) {c : Col} {i j : I} {b : Fin Wg}
    (ha : Active k c i j b) (ht : ¬(i ∈ T ∧ j ∈ T)) (l : ℕ) (X : Obs) (u : V) (w : Ks) :
    energy (matrix k D (order k T) c T l X u w) ≤ 1 := by
  let F := matrix k D (order k T) c T l X u w
  let G : Unit → Ks → ℝ := fun _ ↦ F w
  have he : F = G ∘ (fun _ ↦ ()) := by
    funext s x
    simp only [F,G,Function.comp_apply,matrix,blank k T ha ht]
  change energy F ≤ 1
  rw [he]
  have hg (a : Unit) (x : Ks) : |G a x| ≤ 1 :=
    LocalPanels.unit k D (order k T) c T l X u w w x
  simpa only [Fintype.card_unit,Nat.cast_one] using
    NativeDiagonal.energy_disclose G (fun _ ↦ ()) hg

def Check (d : ℕ) (T : Rows) (R : (Rows) → (Col) → ℕ → ℕ → Prop) :=
  reserve k d ≤ T.card ∧ ∀ c i j b, Active k c i j b → i ∈ T → j ∈ T →
    ∀ l, b.val ≤ l → l < W →
    ∃ U : Rows, Disjoint T U ∧ reserve k d ≤ U.card ∧ R U c l (free k d U)

def Fits (d : ℕ) (D : offer) (T : Rows) :=
  Check k d T (fun U c l a ↦ ∀ X u w, energy (cell k D U c l X u w) ≤ (2:ℝ)^a)

def Ranked (d : ℕ) (D : offer) (T : Rows) :=
  Check k d T (fun U c l a ↦ ∀ X u w, (Matrix.of (cell k D U c l X u w)).rank ≤ 2^a)

def Interactive (d : ℕ) (D : offer) (T : Rows) := Check k d T (Screen k D)

theorem allows {d : ℕ} {D : offer} {T : Rows} (h : Fits k d D T) :
    LocalPanels.Allows k d D (order k T) := by
  intro c i j b ha l hl hw
  by_cases hi : i ∈ T ∧ j ∈ T
  · obtain ⟨U,hu,hc,hf⟩ := h.2 c i j b ha hi.1 hi.2 l hl hw
    refine ⟨U,hc,fun X u w ↦ ?_⟩
    rw [collapse k D T U hu ha hi]
    exact hf X u w
  refine ⟨T,h.1,fun X u w ↦ ?_⟩
  exact (empty k D T ha hi l X u w).trans (one_le_pow₀ (by norm_num))

theorem rank {d : ℕ} {D : offer} {T : Rows} (h : Ranked k d D T) : Fits k d D T := by
  refine ⟨h.1,fun c i j b ha hi hj l hl hw ↦ ?_⟩
  obtain ⟨U,hu,hc,hf⟩ := h.2 c i j b ha hi hj l hl hw
  refine ⟨U,hu,hc,fun X u w ↦ ?_⟩
  have hb (s x : Ks) : |cell k D U c l X u w s x| ≤ 1 := by
    rw [← collapse k D T U hu ha ⟨hi,hj⟩]
    exact LocalPanels.unit k D (order k T) c U l X u w s x
  refine (NativeDiagonal.energy_rank _ hb).trans ?_
  exact_mod_cast hf X u w

theorem random {d : ℕ} {D : offer} {T : Rows} (h : Interactive k d D T) : Fits k d D T := by
  refine ⟨h.1,fun c i j b ha hi hj l hl hw ↦ ?_⟩
  obtain ⟨U,hu,hc,hf⟩ := h.2 c i j b ha hi hj l hl hw
  exact ⟨U,hu,hc,fun X u w ↦ NativeDiagonal.random_energy (protocol k hw hf X u w)⟩

end

/-! ## Fresh GSW security from one block and disjoint comparison rows -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

open PrecisionGates (twoWidths twoWidths_fits)

def Eligible (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, Fits i (d (atRoot i)) (D i) T

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (h : Eligible d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine LocalPanels.original d hd hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨T,ht⟩ := hi
  exact ⟨order i T,allows i ht⟩

theorem by_rank (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ T : Sets i, Ranked i (d (atRoot i)) (D i) T) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine security d hd hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨T,ht⟩ := hi
  exact ⟨T,rank i ht⟩

theorem interactive (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, ∃ T : Sets i, Interactive i (d (atRoot i)) (D i) T) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine security d hd hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨T,ht⟩ := hi
  exact ⟨T,random i ht⟩

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitKey
