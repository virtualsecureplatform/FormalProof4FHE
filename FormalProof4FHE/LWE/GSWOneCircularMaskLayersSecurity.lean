import FormalProof4FHE.LWE.GSWOneCircularMaskLayersParameters

/-! # Shared Boolean gates on the full stored GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskLayers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeParity (Informed Control Quiet Slice selectRow)
open IntervalCover (radiusAt)
open SharedLayers (Simple Reader)
open IntervalDepth (law)
open DigitSlice (Observers)

/-! ## Allowed features on a selected set of mask rows -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "lift" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "w" => width (FreeSet.index k)
local notation "G" d:arg => groups (width (FreeSet.index k)) d
local notation "Col" => Fin (count k)
local notation "view" => StoredParity.Circuit.View k

abbrev Pools (d : ℕ) := Fin (count k) → Fin (G d) × Fin w ↪ Fin (dimension k)

def layout (d : ℕ) (h : G d * w ≤ N) : Pools k d :=
  fun _ ↦ finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)

variable {d m : ℕ}

def Allowed (P : Pools k d) (m : ℕ) (J : Col → Prop) (D : Informed k) :=
  ∀ s j, J j → ∀ a (X : Bits (G d) → Obs), Slice j (selectRow (P j) a) X →
    ∃ S : Set (view → Bool), Simple w S (fun x ↦ save (X x)) ∧ Reader S m d (D s)

theorem quiet {P : Pools k d} {J : Col → Prop} {D : Informed k}
    (ha : Allowed k P m J D) (hw : 2 ≤ w) (hd : d ≤ depth k)
    (s : Ks) (j : Col) (hj : J j) (a : Fin (G d) → Fin w) :
    Quiet j (selectRow (P j) a) (corr k m) (lift (D s)) := by
  intro X hx
  obtain ⟨S,hs,h⟩ := ha s j hj a X hx
  intro σ hσ
  exact (SharedLayers.average h hs hw (show SharedLayers.Fits (G d) d w from le_rfl)
    σ hσ).trans (estimate k m hd)

theorem wires_short {n : ℕ} (hw : 2 ≤ w)
    {j : Col} {e : Fin n ↪ Fin N} {X : Bits n → Obs} (h : Slice j e X) :
    Simple w wire (fun x ↦ save (X x)) := by
  apply SharedLayers.local_input
  rintro f ⟨_,⟨⟨z,c,b⟩,rfl⟩,rfl⟩
  simp only [Function.comp_def,readView_storeTranscript]
  cases z with
  | none =>
    refine ⟨∅,by simp; omega,fun x y _ ↦ ?_⟩
    simp only [bit,h.1 x y]
  | some r =>
    by_cases hr : ∃ i, e i = r
    · obtain ⟨i,rfl⟩ := hr
      refine ⟨{i},by simp; omega,fun x y hxy ↦ ?_⟩
      have he : (X x).1 (e i) c = (X y).1 (e i) c :=
        h.2 _ _ _ _ (fun u hu _ ↦ hxy u (by simp [e.injective hu]))
      simp only [bit,he]
    refine ⟨∅,by simp; omega,fun x y _ ↦ ?_⟩
    have he : (X x).1 r c = (X y).1 r c := h.2 _ _ _ _ (fun i hi _ ↦ (hr ⟨i,hi⟩).elim)
    simp only [bit,he]

theorem admit_wires (P : Pools k d) (hw : 2 ≤ w) {D : Informed k}
    (h : ∀ s, Reader wire m d (D s)) (J : Col → Prop) : Allowed k P m J D :=
  fun s _ _ _ _ hx ↦ ⟨_,wires_short k hw hx,h s⟩

end

/-! ## Real versus zero and ideal estimates with variable pools -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "lift" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "R" => radiusAt k
local notation "t" => retries k
local notation "w" => width (FreeSet.index k)
local notation "G" d:arg => groups (width (FreeSet.index k)) d
local notation "Col" => Fin (count k)

open NativePublic (shift)
open IntervalAC0 (gap idealGap combined)

variable {d m : ℕ} {P : Pools k d} {D : Informed k}
    (hw : 2 ≤ width (FreeSet.index k)) (hd : d ≤ depth k)

include hw hd in
theorem translated {J : Col → Prop} (ha : Allowed k P m J D) (Z T : Move)
    (h : ∀ s j, NativeParity.offset s (Z s - T s) j ≠ 0 → J j) :
    gap k D Z T ≤ charge k m := by
  have hu := NativeParity.averaged R t (show q = 2^W by unfold modulus; rfl)
    (by unfold width scale; positivity) (positive k m) P (fun s ↦ Z s - T s)
    (fun s ↦ shift (T s) (lift (D s)))
    (fun s j hj a ↦ (quiet k ha hw hd s j (h s j hj) a).shift _)
  have he (s : Ks) : T s + (Z s - T s) = Z s := by abel
  simp only [combined,he,add_zero] at hu
  refine hu.trans ?_
  have hc : G d * w ≤ N := by
    have h' := Fintype.card_le_of_embedding
      (P (publicColumn (native k) (n := N) (NativePublic.first k)))
    simpa only [Fintype.card_prod,Fintype.card_fin] using h'
  have hh : G d ≤ N := (Nat.le_mul_of_pos_right _ (by omega : 0 < w)).trans hc
  unfold charge NativeParity.price
  gcongr

include hw hd in
theorem zero (ha : Allowed k P m (Control k) D) :
    gap k D mark 0 ≤ charge k m := by
  apply translated k hw hd ha
  intro s j hj
  rw [Pi.zero_apply,sub_zero] at hj
  exact NativeParity.control_of_offset k s j hj

include hw hd in
theorem ideal (ha : Allowed k P m (fun _ ↦ True) D) (Z : Move) :
    idealGap k D Z ≤ charge k m := by
  let T (v : Y) (s : Ks) := Z s + (0,v)
  have hb (v) : gap k D Z (T v) ≤ charge k m :=
    translated k hw hd ha _ _ (fun _ _ _ ↦ trivial)
  have hm (s) : score fair (D s) = 𝔼 v : Y, law k µ (T v) s (D s) :=
    (ProjectedBatch.averaged k µ (D s) s (Z s)).symm
  refine le_trans ?_ (Finset.expect_le Finset.univ_nonempty fun v _ ↦ hb v)
  rw [idealGap]
  unfold gap
  rw [Finset.expect_comm (f := fun v s ↦ |law k µ Z s (D s) - law k µ (T v) s (D s)|)]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  conv_lhs =>
    rw [hm,← Finset.expect_const (ι := Y) Finset.univ_nonempty (law k µ Z s (D s)),
      ← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Unconditional interval security with a growing number of layers -/

section

def Bounded (k m : ℕ) (F : ViewObserver k) :=
  ∃ d ≤ depth k, Reader (wires k) m d F

def Covered (k m : ℕ) (F : ViewObserver k) :=
  ∃ d ≤ depth k, ∃ P : Pools k d, Allowed k P m (Control k) (fun _ ↦ F)

theorem uniform (B : Polynomial ℕ) (D : ∀ k, Informed k)
    (hd : ∀ᶠ k in atTop, ∃ d ≤ depth k, ∀ s, Reader (wires k) (B.eval k) d (D k s))
    (Z : ∀ k, Bits (dimension k) → HelperEntropy.Observation k) :
    negligible (fun k ↦ ENNReal.ofReal (IntervalAC0.idealGap k (D k) (Z k))) := by
  refine negligible_of_eventuallyLE ?_ (small B)
  filter_upwards [supports,hd] with i hi ht
  obtain ⟨d,h,hf⟩ := ht
  obtain ⟨hw,hp⟩ := hi d h
  exact ENNReal.ofReal_le_ofReal
    (ideal i hw h (admit_wires i (layout i d hp) hw hf _) _)

theorem criterion (B : Polynomial ℕ) (F : Observers)
    (h : ∀ᶠ i in atTop, Covered i (B.eval i) (F i)) : DigitSlice.Secure noise F := by
  refine negligible_of_eventuallyLE ?_ (small B)
  filter_upwards [supports,h] with i hi hf
  obtain ⟨d,hd,P,ha⟩ := hf
  exact ENNReal.ofReal_le_ofReal ((IntervalAC0.advantage_le i _).trans
    (zero i (hi d hd).1 hd ha))

theorem secure (B : Polynomial ℕ) (F : Observers)
    (h : ∀ᶠ i in atTop, Bounded i (B.eval i) (F i)) : DigitSlice.Secure noise F := by
  apply criterion B F
  filter_upwards [supports,h] with i hi hf
  obtain ⟨d,hd,hr⟩ := hf
  obtain ⟨hw,hp⟩ := hi d hd
  exact ⟨d,hd,_,admit_wires i (layout i d hp) hw (fun _ ↦ hr) _⟩

theorem family : Operational.Reusable noise ∧
    ∀ (B : Polynomial ℕ) (F : Observers), (∀ᶠ i in atTop, Bounded i (B.eval i) (F i)) →
      DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskLayers
