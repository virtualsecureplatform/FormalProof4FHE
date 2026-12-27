import FormalProof4FHE.LWE.GSWOneCircularLocalPanelsSecurity
import FormalProof4FHE.LWE.GSWOneCircularPairRowsOrder

/-! # Separating one mask digit from a disjoint block of responses -/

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

/-! ## Comparing two disjoint blocks of secret positions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))
local notation "high" => NativeHints.upperPart k Finset.univ

theorem inside (U : Rows) {c : Col} (h : internal k U c) (s : Ks) :
    upperPart k U s c = high s c := by
  obtain ⟨i,j,b,⟨rfl,hne,_⟩,hi,hj⟩ := h
  rw [NativeHints.upper_pair k U s i j b hi hj hne,
    NativeHints.upper_pair k all s i j b (Finset.mem_univ _) (Finset.mem_univ _) hne]

theorem elsewhere (U : Rows) (s : Ks) (c : Col) (h : ¬internal k U c) :
    upperPart k U s c = 0 := by
  revert h
  refine NativeCarry.each k (P := fun a ↦ ¬internal k U a → upperPart k U s a = 0) ?_ ?_ c
  · exact fun i _ ↦ NativeHints.upper_public k U s i
  rintro ⟨i,j⟩ b h
  cases j using Fin.cases with
  | zero =>
    exact NativeHints.upper_elsewhere k U s (i,0) b (by simp [NativeHints.internal])
  | succ j =>
    by_cases he : NativeHints.internal k U (i,j.succ)
    · simp only [NativeHints.internal,Fin.cases_succ] at he
      rw [NativeHints.upper_pair k U s i j b he.1 he.2.1 he.2.2]
      exact ite_eq_right fun ht ↦ h ⟨i,j,b,⟨rfl,he.2.2,ht.1⟩,he.1,he.2.1⟩
    exact NativeHints.upper_elsewhere k U s (i,j.succ) b he

theorem blank (T : Rows) {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b)
    (ht : ¬(i ∈ T ∧ j ∈ T)) (s : Ks) : prior k (order k T) c T s = 0 := by
  funext a
  rw [prior,Pi.zero_apply]
  split
  · rename_i h
    obtain ⟨v,w,b',hb,hv,hw⟩ := h
    rw [earlier,Pivotal.initial]
    refine ite_eq_right fun hh ↦ ?_
    have he := PairRows.ordered k T hh.le
    rw [PairRows.key_eq k T hb,ite_eq_left ⟨hv,hw⟩,PairRows.key_eq k T ha,ite_eq_right ht] at he
    omega
  rfl

theorem full (T U : Rows) (h : Disjoint T U) {c : Col} {i j : I} {b : Fin Wg}
    (ha : Active k c i j b) (ht : i ∈ T ∧ j ∈ T) (s : Ks) :
    prior k (order k T) c U s = upperPart k U s := by
  funext a
  rw [prior]
  split
  · rename_i hu
    rw [inside k U hu s,earlier,Pivotal.initial]
    obtain ⟨v,w,b',hb,hv,_⟩ := hu
    have he : PairRows.key k T a < PairRows.key k T c := by
      rw [PairRows.key_eq k T hb,ite_eq_right (fun hx ↦ Finset.disjoint_left.mp h hx.1 hv),
        PairRows.key_eq k T ha,ite_eq_left ht]
      exact Nat.succ_pos _
    exact ite_eq_left ((PairRows.strictly k T he.ne).mpr he)
  rename_i hu
  exact (elsewhere k U s a hu).symm

end

/-! ## The shared key data in a local comparison -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "Rows" => Finset (Fin (dimension k))
local notation "all" => (Finset.univ : Finset (Fin (dimension k)))

local notation "offer" => ViewObserver k

open IntervalBits (bitAt)

/-- All mask bits except digit l in the rows U of column c. -/
def Same (U : Rows) (c : Col) (l : ℕ) (A B : Mask) :=
  ∀ i a (t : Fin W), ¬ (i ∈ U ∧ a = c ∧ t.val = l) →
    bitAt k (A i a) t.val = bitAt k (B i a) t.val

def vary (U : Rows) (c : Col) (l : ℕ) (A : Mask) (u : V) (w x : Ks) :=
  table k c l A u (mix U x w)

theorem fixed (U : Rows) (c : Col) {l : ℕ} (hl : l < W) (A : Mask) (u : V) (w x y : Ks) :
    Same k U c l (vary k U c l A u w x) (vary k U c l A u w y) := by
  intro i a t h
  by_cases hi : i ∈ U
  · exact BitPlane.varies k c hl A u _ _ i a t (fun hu ↦ h ⟨hi,hu⟩)
  simp [vary,BitPlane.table,maskAt,BitPlane.signed,PanelBlock.mix,hi]

theorem exposed (U : Rows) (b : Y) (s : Ks) : expose k U (b + upperPart k U s) = expose k U b := by
  rw [NativeHints.expose_add,NativeHints.cancel_upper,add_zero]

/-- Only the chosen bits and the responses that vary with the private block
need to be kept apart. The protocol can use all the other data in common. -/
def Screen (D : offer) (U : Rows) (c : Col) (l a : ℕ) :=
  ∀ (A : Mask) (b : Y), ∃ F : Y → Mask → ℝ, Random 1 a F ∧
    ∀ B y, Same k U c l A B → expose k U y = expose k U b → test k D (B,y) = F y B

noncomputable def cell (D : offer) (U : Rows) (c : Col) (l : ℕ) (X : Obs) (u : V) (w : Ks) : Sq :=
  fun s x ↦ test k D (vary k U c l X.1 u w x,X.2 + upperPart k U s)

theorem protocol {D : offer} {U : Rows} {c : Col} {a l : ℕ} (hl : l < W)
    (h : Screen k D U c l a) (X : Obs) (u : V) (w : Ks) :
    Random 1 a (cell k D U c l X u w) := by
  obtain ⟨F,hf,he⟩ := h (vary k U c l X.1 u w w) X.2
  let b := fun s ↦ X.2 + upperPart k U s
  let A := vary k U c l X.1 u w
  have ht : cell k D U c l X u w = fun s x ↦ F (b s) (A x) :=
    funext fun s ↦ funext fun x ↦ he _ _ (fixed k U c hl X.1 u w w x) (exposed k U X.2 s)
  rw [ht]
  exact hf.pull b A

theorem collapse (D : offer) (T U : Rows) (h : Disjoint T U)
    {c : Col} {i j : I} {b : Fin Wg} (ha : Active k c i j b) (ht : i ∈ T ∧ j ∈ T)
    (l : ℕ) (X : Obs) (u : V) (w : Ks) :
    matrix k D (order k T) c U l X u w = cell k D U c l X u w := by
  funext s x
  simp only [matrix,entry,cell,vary,Prod.fst_add,Prod.snd_add,add_zero,full k T U h ha ht s]

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitKey
