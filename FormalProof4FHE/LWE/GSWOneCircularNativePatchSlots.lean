import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureRandom

/-! # Selective mask translations for the internal products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePatch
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

open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativeMeasure (offset_add law)
open NativeHints (record adjust internal)
open NativeUnit (active)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## A gadget addition restricted to the interior mask entries -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Col" => Fin (count k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "lvl" => Fin Wg
local notation "V" => Fin (dimension k) → ZMod (modulus k)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (product factor gadgetBlock
  signal_product at_public at_level)
open NativePad (field field_level field_public columns)
open NativeHints (body proxy proxy_eq)

def put (A : Cells) (v : V) (c : Col) : V :=
  match field k c with
  | none => 0
  | some (i,u,l) => Fin.cases 0 (fun j ↦
      if i ∈ A ∧ j ∈ A ∧ i ≠ j then Pi.single j (v i * 2^l.val) else 0) u

def patch (A : Cells) (v : V) : Obs := ((fun j c ↦ put k A v c j),0)

theorem public_slot (A : Cells) (v : V) (j : Fin pub) :
    put k A v (row j) = 0 := by simp [put,field_public]

theorem body_slot (A : Cells) (v : V) (i : Fin N) (l : lvl) :
    put k A v (levelRow k (i,0) l) = 0 := by simp [put,field_level]

theorem mask_slot (A : Cells) (v : V) (i j : Fin N) (l : lvl) :
    put k A v (levelRow k (i,j.succ) l) =
      if i ∈ A ∧ j ∈ A ∧ i ≠ j then Pi.single j (v i * 2^l.val) else 0 := by
  simp [put,field_level]

theorem patch_add (A : Cells) (u v : V) :
    patch k A (u+v) = patch k A u + patch k A v := by
  refine Prod.ext ?_ (zero_add _).symm
  ext j c
  change put k A (u+v) c j = put k A u c j + put k A v c j
  apply columns k (P := fun b ↦ put k A (u+v) b j = put k A u b j + put k A v b j) _ _ c
  · intro a
    simp [public_slot]
  intro i p l
  cases p using Fin.cases with
  | zero => simp [body_slot]
  | succ r =>
    simp only [mask_slot,Pi.add_apply,add_mul,Pi.single_add]
    split <;> simp

theorem patch_offset (s : Ks) (A : Cells) (v : V) (c : Col) :
    offset s (patch k A v) c = -(binaryEmbed s ⬝ᵥ put k A v c) := by
  simp only [NativeParity.offset,patch,Pi.sub_apply,Pi.zero_apply,zero_sub,vecMul]

theorem patch_signal (A : Cells) (s : Ks) :
    body k A s + offset s (patch k A (binaryEmbed s)) = StoredParity.signal g pub s := by
  rw [← signal_product]
  funext c
  rw [Pi.add_apply,patch_offset,body]
  apply columns k (P := fun b ↦ (gadgetBlock k *ᵥ proxy k A s) b +
    -(binaryEmbed s ⬝ᵥ put k A (binaryEmbed s) b) = (gadgetBlock k *ᵥ product k s) b) _ _ c
  · intro j
    simp [at_public,public_slot]
  intro i u l
  rw [at_level,at_level,proxy_eq]
  cases u using Fin.cases with
  | zero => simp [body_slot,internal]
  | succ j =>
    by_cases h : i ∈ A ∧ j ∈ A ∧ i ≠ j
    · cases hi : s i <;> cases hj : s j <;>
        simp [internal,mask_slot,h,product,Worst.PublicRelation.Lifted.factor,
          binaryEmbed,hi,hj,dotProduct_single]
    · simp [internal,mask_slot,h]

theorem stamp_col (s : Ks) (c : Col) : offset s (mark s) c =
    NativePad.mark k (NativePad.message k s) none c -
      binaryEmbed s ⬝ᵥ fun r ↦ NativePad.mark k (NativePad.message k s) (some r) c := by
  rw [← NativePad.mark_stamp]
  rfl

theorem stamp_offset (s : Ks) : offset s (mark s) = StoredParity.signal g pub s := by
  rw [← signal_product]
  funext c
  apply columns k (P := fun b ↦ offset s (mark s) b =
    (gadgetBlock k *ᵥ product k s) b) _ _ c
  · intro j
    simp [stamp_col,NativePad.mark,field_public,at_public]
  intro i u l
  refine (stamp_col k s (levelRow k (i,u) l)).trans (Eq.trans ?_ (at_level k _ (i,u) l).symm)
  cases u using Fin.cases with
  | zero =>
    cases hi : s i <;>
      simp [NativePad.mark,field_level,product,Worst.PublicRelation.Lifted.factor,
        NativePad.message,binaryEmbed,hi]
  | succ j =>
    have he : (fun r ↦ NativePad.mark k (NativePad.message k s) (some r)
        (levelRow k (i,j.succ) l)) = (Pi.single j (NativePad.message k s i l) : V) := by
      funext r
      simp [NativePad.mark,field_level,Pi.single_apply,eq_comm]
    rw [he,dotProduct_single]
    cases hi : s i <;> cases hj : s j <;>
      simp [NativePad.mark,field_level,product,Worst.PublicRelation.Lifted.factor,
        NativePad.message,binaryEmbed,hi,hj]

theorem adjusted (A : Cells) (s : Ks) :
    offset s (adjust k A (record k A s)) = body k A s := by
  simp only [NativeParity.offset,adjust,vecMul_neg,zero_sub,neg_neg,vecMul_transpose,body,proxy,
    mulVec_mulVec]

end

/-! ## Active bits disappear from the translated distribution -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Cells" => Finset (Fin (dimension k))
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (modulus k)

open NativeBlock (Apart Price Few shortfall)
open NativeUnit (active_moment)
open NativeResize (priced pricing query)
open NativeHints (translated)

def joint (w s : Ks) : V := binaryEmbed s + binaryEmbed (NativeUnit.switch k s w)

def masked (A : Cells) (z : Ks) : Label := fun s ↦ mark s + patch k A (binaryEmbed z)

def simulate (A : Cells) (w : Ks) : Label := fun s ↦
  adjust k A (record k A s) + patch k A (joint k w s)

theorem fixed (A : Cells) (w s v : Ks) (hv : Apart (active k A w) s v) :
    joint k w v = joint k w s := by
  funext i
  by_cases hi : i ∈ active k A w
  · obtain ⟨_,hw⟩ := Finset.mem_filter.mp hi
    simp only [joint,Pi.add_apply,binaryEmbed,NativeUnit.switch,hw]
    cases v i <;> cases s i <;> simp
  simp only [joint,Pi.add_apply,binaryEmbed,NativeUnit.switch,hv i hi]
  rfl

theorem constant (A : Cells) (w s v : Ks) (hv : Apart (active k A w) s v) :
    simulate k A w v = simulate k A w s := by
  have he : record k A v = record k A s := by
    funext i
    exact hv i.val (fun h ↦ (Finset.mem_compl.mp i.property) (Finset.mem_filter.mp h).1)
  rw [simulate,simulate,he,fixed k A w s v hv]

theorem same_phase (A : Cells) (w s : Ks) :
    offset s (masked k A (NativeUnit.switch k s w) s) = offset s (simulate k A w s) := by
  rw [masked,simulate,joint,patch_add,offset_add,offset_add,offset_add,stamp_offset,adjusted,
    ← patch_signal k A s,add_assoc]

theorem same_law (A : Cells) (w s : Ks) (d : offer) :
    law k (masked k A (NativeUnit.switch k s w)) s d =
      score (translated k s (simulate k A w s)) d := by
  have hh (Z : Obs) : score (translated k s Z) d = run (fresh k) s Z (rawTest d) :=
    (NativeResize.query_fresh k d Z s).symm
  rw [law,hh,offset_run,offset_run (fresh k) s (simulate k A w s),same_phase]

theorem averaged (A : Cells) (d : offer) :
    (𝔼 z, 𝔼 s, |law k (masked k A z) s d - score uniformView d|) =
    𝔼 w, 𝔼 s, |score (translated k s (simulate k A w s)) d - score uniformView d| := by
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset Ks))
    (f := fun w s ↦ |score (translated k s (simulate k A w s)) d - score uniformView d|)]
  apply Finset.expect_congr rfl
  intro s _
  symm
  refine Fintype.expect_equiv ((NativeUnit.involutive k s).toPerm _) _ _ fun w ↦ ?_
  exact congrArg (fun y ↦ |y - score uniformView d|) (same_law k A w s d).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePatch
