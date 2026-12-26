import FormalProof4FHE.LWE.GSWOneCircularNativeNoisyCircuit
import FormalProof4FHE.LWE.GSWOneCircularNativeUnitStored
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftBit

/-! # Setting or removing one control by conditioning on a secret bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHold
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full

/-! ## Conditioning on one bit of the encryption key through public translations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → Bits (dimension k)
local notation "target" => stamp (native k) (publicSamples k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

noncomputable def bias (d : offer) (s t : Ks) :=
  observe k d s t - score idealView d

noncomputable def mean (d : offer) (x : Label) :=
  𝔼 s, bias k d s (x s)

def move (d : offer) (i : Fin N) (b : Bool) (A : Mask) :=
  shifted k d (Leakage.delta k i b A)

theorem mean_eq (d : offer) (x : Label) :
    mean k d x = (𝔼 s, observe k d s (x s)) - score idealView d := by
  simp only [mean,bias,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

theorem mean_real (d : offer) :
    mean k d id = score realView d - score idealView d := by
  rw [mean_eq,NativeUnit.real_score]
  rfl

theorem centered (d : offer) (s t : Ks) :
    bias k d s t =
      Leakage.centered k 0 (fun X ↦ Leakage.readout k d (X + target t)) s := by
  rw [bias,fresh_eq,Leakage.centered,Leakage.mean_add]
  refine congrArg₂ (· - ·) ?_ ?_
  · simp only [freshAt,PartialSearch.event,Leakage.atSecret,Leakage.readout,
      Sketch.accept,Pi.zero_apply,add_zero,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,HelperEntropy.exchange,encode]
  simp only [Leakage.mean,score,GSWOneCircular.ideal,
    PartialSearch.event,expectation_map]
  rfl

theorem shifted_bias (d : offer) (s t : Ks) (z : Obs) :
    bias k (shifted k d z) s t =
      Leakage.centered k 0 (fun X ↦ Leakage.readout k d (X + z + target t)) s := by
  rw [centered]
  refine congrArg (fun f ↦ Leakage.centered k 0 f s) ?_
  funext X
  simp only [Leakage.readout,NativeShift.shifted,unpack,readView_storeTranscript,add_right_comm X]

theorem select (d : offer) (i : Fin N) (b : Bool) (s t : Ks) :
    (𝔼 A, bias k (move k d i b A) s t) = if s i = b then bias k d s t else 0 := by
  simp only [move,shifted_bias]
  rw [centered,← Leakage.center_shift k i b,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem filter_mean (d : offer) (i : Fin N) (b : Bool) (x : Label) :
    (𝔼 A, mean k (move k d i b A) x) = 𝔼 s, if s i = b then bias k d s (x s) else 0 := by
  unfold mean
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦ select k d i b s _

theorem split (d : offer) (i : Fin N) (x : Label) :
    mean k d x =
      (𝔼 A, mean k (move k d i false A) x) + 𝔼 A, mean k (move k d i true A) x := by
  rw [filter_mean,filter_mean,← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun s _ ↦ by cases s i <;> simp

/-- Leave one control set to zero in the auxiliary experiment. -/
def omitAt (i : Fin N) (s : Ks) : Ks := Function.update s i false

def gadget (i : Fin N) := target (NativeUnit.one k i)
def part (i : Fin N) (b : Bool) : Obs := if b then gadget k i else 0

theorem mark_eq (i : Fin N) (s : Ks) :
    target s = target (omitAt k i s) + part k i (s i) := by
  by_cases h : s i = false
  · have he : omitAt k i s = s := by simp [omitAt,← h]
    rw [he,h,part]
    simp
  have ht : s i = true := by cases hv : s i <;> simp_all
  rw [ht,part,ite_eq_left rfl,gadget,← NativePad.mark_stamp,← NativePad.mark_stamp,
    ← NativePad.mark_stamp]
  have he (u : Option (Fin N)) (c : Fin M) :
      NativePad.mark k (NativePad.message k s) u c =
        NativePad.mark k (NativePad.message k (omitAt k i s)) u c +
          NativePad.mark k (NativePad.message k (NativeUnit.one k i)) u c := by
    unfold NativePad.mark
    cases NativePad.field k c with
    | none => simp
    | some p =>
      obtain ⟨r,j,l⟩ := p
      by_cases hr : r = i <;>
        simp [NativePad.message,omitAt,binaryEmbed,NativeUnit.one,hr,ht]
  exact Prod.ext (funext fun j ↦ funext fun c ↦ he (some j) c) (funext fun c ↦ he none c)

theorem bias_translate (d : offer) (z : Obs) (s t v : Ks)
    (h : target t + z = target v) :
    bias k (shifted k d z) s t = bias k d s v := by
  rw [shifted_bias,centered]
  simp only [add_right_comm _ z,add_assoc,h]

theorem shift_twice (d : offer) (z w : Obs) :
    shifted k (shifted k d z) w = shifted k d (w+z) := by
  funext v
  simp only [NativeShift.shifted,unpack,readView_storeTranscript,add_assoc]

end

/-! ## Moving a fixed challenge between the fresh key and the omitted control -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "Mask" => PlantedMasks.Mask k
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → Bits (dimension k)
local notation "target" => stamp (native k) (publicSamples k)

def choice (i : Fin N) (z : Bool → Obs) (b : Bool) (A : Mask) : Obs :=
  Leakage.delta k i b A + z b

theorem pieces (d : offer) (i : Fin N) (x y : Label) (z : Bool → Obs)
    (h : ∀ s, target (y s) + z (s i) = target (x s)) :
    mean k d x =
      (𝔼 A, mean k (shifted k d (choice k i z false A)) y) +
        𝔼 A, mean k (shifted k d (choice k i z true A)) y := by
  have ha (b : Bool) :
      (𝔼 A, mean k (shifted k d (choice k i z b A)) y) =
        𝔼 A, mean k (move k d i b A) x := by
    have hm (A : Mask) : shifted k d (choice k i z b A) = move k (shifted k d (z b)) i b A :=
      (shift_twice k d (z b) (Leakage.delta k i b A)).symm
    simp_rw [hm]
    rw [filter_mean,filter_mean]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    by_cases hb : s i = b
    · rw [ite_eq_left hb,ite_eq_left hb]
      exact bias_translate k d _ _ _ _ (by rw [← hb]; exact h s)
    rw [ite_eq_right hb,ite_eq_right hb]
  rw [ha,ha]
  exact split k d i x

theorem remove (d : offer) (i : Fin N) :
    mean k d (omitAt k i) =
      (𝔼 A, mean k (shifted k d (choice k i (-part k i) false A)) id) +
        𝔼 A, mean k (shifted k d (choice k i (-part k i) true A)) id := by
  apply pieces
  intro s
  rw [id_eq,mark_eq k i s,Pi.neg_apply,add_neg_cancel_right]

theorem insert (d : offer) (i : Fin N) :
    mean k d id =
      (𝔼 A, mean k (shifted k d (choice k i (part k i) false A)) (omitAt k i)) +
        𝔼 A, mean k (shifted k d (choice k i (part k i) true A)) (omitAt k i) :=
  pieces k d i id (omitAt k i) (part k i) (fun s ↦ (mark_eq k i s).symm)

theorem twice (f : Bool → Mask → ℝ) :
    ∃ b A, |(𝔼 A, f false A) + 𝔼 A, f true A| ≤ |f b A| + |f b A| := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Bool × Mask ↦ |f p.1 p.2|) Finset.univ_nonempty
  have hh (b : Bool) : |𝔼 A, f b A| ≤ |f p.1 p.2| := (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun A _ ↦ hp (b,A) (Finset.mem_univ _))
  exact ⟨p.1,p.2,(abs_add_le _ _).trans (add_le_add (hh false) (hh true))⟩

theorem omitted_bound (d : offer) (i : Fin N) :
    ∃ z : Obs, |mean k d (omitAt k i)| ≤
      |mean k (shifted k d z) id| + |mean k (shifted k d z) id| := by
  obtain ⟨b,A,ha⟩ := twice k (fun b A ↦ mean k (shifted k d (choice k i (-part k i) b A)) id)
  exact ⟨choice k i (-part k i) b A,by rw [remove]; exact ha⟩

noncomputable def change (d : offer) (i : Fin N) (x : Label) :=
  mean k (shifted k d (gadget k i)) x - mean k d x

theorem change_bound (d : offer) (i : Fin N) :
    ∃ z : Obs, |change k d i id| ≤ |change k (shifted k d z) i (omitAt k i)| +
      |change k (shifted k d z) i (omitAt k i)| := by
  let z := choice k i (part k i)
  let f := fun b A ↦ change k (shifted k d (z b A)) i (omitAt k i)
  obtain ⟨b,A,ha⟩ := twice k f
  refine ⟨z b A,le_trans ?_ ha⟩
  apply le_of_eq
  refine congrArg abs ?_
  rw [change,insert k _ i,insert k d i,add_sub_add_comm]
  simp only [f,change,Finset.expect_sub_distrib,z,shift_twice,add_comm (gadget k i)]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHold
