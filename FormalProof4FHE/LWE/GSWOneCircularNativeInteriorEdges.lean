import FormalProof4FHE.LWE.GSWOneCircularNativePatchStored
import FormalProof4FHE.LWE.GSWOneCircularSwitchUnread

/-! # Removing internal products and absorbing their effect in unread rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeInterior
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
open Mini.Remix (atRoot smaller square_bound)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativeMeasure (law real_law zero_law)
open NativeHints (translated record adjust)
open NativePatch (patch stamp_offset adjusted patch_signal)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice (whole)
open Switch.Slice.Partial.Graph.Gates (independent)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy uses minimum miss failure)
open Switch.Slice.Partial.Graph.Gates.Unread (loss failure_bound negligible_loss count_heavy)

/-! ## Removing all internal products in a secret block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
open NativeBlock (Price Apart Consistent shortfall)

/-- Retain the affine part and every product with an endpoint outside the
chosen set. The translation depends only on the remaining secret bits. -/
def outside (T : Choice) : Move := fun s ↦ adjust k (T s) (record k (T s) s)

theorem outside_fixed (T : Choice) (ht : Consistent T) (s v : Ks) (h : Apart (T s) s v) :
    outside k T v = outside k T s := by
  unfold outside
  rw [ht s v h]
  refine congrArg (adjust k (T s)) ?_
  funext j
  exact h j.val (Finset.mem_compl.mp j.property)

theorem outside_price (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) (T : Choice) (ht : Consistent T) :
    (𝔼 s, |law k (outside k T) s d - score idealView d|) ≤
      δ + 𝔼 s, shortfall k D (T s) := by
  have hh (s : Ks) : law k (outside k T) s d = score (translated k s (outside k T s)) d :=
    NativeResize.query_fresh k d _ s
  simp only [hh]
  apply NativeResize.priced k P hp hδ d hd _ T ht
  intro s
  refine ⟨{NativeBlock.row k (NativeResize.query k d (outside k T s))},by simp,fun v hv ↦ ?_⟩
  simp only [Finset.mem_singleton,Function.comp_apply,outside_fixed k T ht s v hv]

theorem outside_offset (T : Choice) (s : Ks) :
    offset s (mark s) =
      offset s (outside k T s) + offset s (patch k (T s) (binaryEmbed s)) := by
  rw [stamp_offset,outside,adjusted,patch_signal]

noncomputable def error (T : Choice) (d : offer) :=
  𝔼 s, |law k mark s d - law k (outside k T) s d|

theorem bound (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) (T : Choice) (ht : Consistent T) :
    |score realView d - score idealView d| ≤
      error k T d + (δ + 𝔼 s, shortfall k D (T s)) := by
  rw [← real_law]
  refine (abs_sub_le _ (𝔼 s, law k (outside k T) s d) _).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score idealView d),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (outside_price k P hp hδ d hd T ht)

end

/-! ## Reading the block of off-diagonal gadget products -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Q" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Mask" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Pos" => Fin (dimension k)
local notation "lvl" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "view" => StoredParity.Circuit.View k

local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
open NativeBlock (Price Apart Consistent shortfall)

open Switch.Slice.Partial.Graph.Owners.Combined.Active (ones)
local notation "Label" => Switch.tag (native k) (publicSamples k) (whole (dimension k))

theorem whole_symm (i : Pos) : (whole N).symm i = .inl i := by
  have he : whole N (.inl i) = i := Fin.ext rfl
  exact (whole N).symm_apply_eq.mpr he.symm

theorem tagged (i j : Pos) (h : i ≠ j) (l : lvl) :
    ∃ z, Label (levelRow k (i,j.succ) l) = some (Triangle.slot i j h,z) := by
  simp [Switch.tag,levelRow,fullLayout,selfKeyLayout,encryptedIndex,
    selfKeyPosition_selfKeyColumn,whole_symm,h]

def Avoids (A : Cells) (V : Entries N) :=
  ∀ u ∈ heavy V (minimum k), (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A

theorem outside_heavy (A : Cells) (V : Entries N) (ha : Avoids k A V)
    (i j : Pos) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    Triangle.slot i j hne ∉ heavy V (minimum k) := by
  intro h
  specialize ha _ h
  rw [Triangle.slot,Half.pair_rank] at ha
  rcases lt_or_gt_of_ne hne with h'|h'
  · simp [min_eq_left h'.le,max_eq_right h'.le,hi,hj] at ha
  simp [min_eq_right h'.le,max_eq_left h'.le,hi,hj] at ha

theorem active_tag (A : Cells) (V : Entries N) (ha : Avoids k A V)
    (s : Ks) (c : Col) (h : offset s (patch k A (binaryEmbed s)) c ≠ 0) :
    ∃ u z, Label c = some (u,z) ∧ u ∉ heavy V (minimum k) := by
  rw [NativePatch.patch_offset] at h
  revert h
  refine NativePad.columns k (P := fun b ↦ -(binaryEmbed s ⬝ᵥ
    NativePatch.put k A (binaryEmbed s) b) ≠ 0 →
      ∃ u z, Label b = some (u,z) ∧ u ∉ heavy V (minimum k)) ?_ ?_ c
  · intro a
    simp [NativePatch.public_slot]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [NativePatch.body_slot]
  | succ j =>
    rw [NativePatch.mask_slot]
    split
    next hh =>
      obtain ⟨hi,hj,hne⟩ := hh
      obtain ⟨z,hz⟩ := tagged k i j hne l
      exact fun _ ↦ ⟨_,z,hz,outside_heavy k A V ha i j hi hj hne⟩
    · simp

/-- A translation invisible to the observer on every input. -/
def Hidden (d : offer) (R : Mask) :=
  ∀ (A : Mask) (b : Body), d (save (A,b)) = d (save (A+R,b))

def Covers (d : offer) (s : Ks) (A : Cells) :=
  ∃ R, Hidden k d R ∧ binaryEmbed s ᵥ* R = offset s (patch k A (binaryEmbed s))

def Available (V : Entries N) (s : Ks) :=
  ∀ u, u ∉ heavy V (minimum k) → ¬ ones s ⊆ rows V u

theorem covers_of_avoids (A : Cells) (V : Entries N) (ha : Avoids k A V)
    (s : Ks) (hs : Available k V s) (f : view → Bool) (hf : uses g pub f V) :
    Covers k (fun X ↦ pure (f X)) s A := by
  let δ := offset s (patch k A (binaryEmbed s))
  have hh (c : Col) : ∃ v : Pos → Q, binaryEmbed s ⬝ᵥ v = δ c ∧
      ∀ r, (∀ u z, Label c = some (u,z) → (u,r) ∈ V) → v r = 0 := by
    by_cases he : δ c = 0
    · exact ⟨0,by simp [he],fun _ _ ↦ rfl⟩
    obtain ⟨u,z,hc,hu⟩ := active_tag k A V ha s c he
    obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp (hs u hu)
    have hi' : s i = true := (Finset.mem_filter.mp hi).2
    refine ⟨Pi.single i (δ c),?_,?_⟩
    · simp [dotProduct_single,binaryEmbed,hi']
    intro r hr
    have hri : r ≠ i := by
      rintro rfl
      exact ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr u z hc⟩)
    simp [hri]
  choose v hv hi using hh
  refine ⟨fun i c ↦ v c i,?_,funext hv⟩
  intro B b
  apply congrArg (fun y ↦ pure y)
  refine hf _ _ ⟨rfl,?_⟩
  intro i c hh'
  change B i c = B i c + v c i
  rw [hi c i hh',add_zero]

theorem equal (T : Choice) (s : Ks) (d : offer) (h : Covers k d s (T s)) :
    law k mark s d = law k (outside k T) s d := by
  obtain ⟨R,hR,he⟩ := h
  rw [law,law,offset_run,offset_run (fresh k) s (outside k T s),outside_offset k T s,← he]
  unfold run score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind]
  let e := Equiv.addRight R
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun noise ↦ ?_
  simp only [liftObserver,show e A = A + R by rfl,Prod.mk_add_mk,add_zero,vecMul_add]
  rw [hR,show binaryEmbed s ᵥ* A + binaryEmbed s ᵥ* R + noise + offset s (outside k T s) =
      binaryEmbed s ᵥ* A + noise + (offset s (outside k T s) + binaryEmbed s ᵥ* R) by abel]

theorem error_unit (T : Choice) (s : Ks) (d : offer) :
    |law k mark s d - law k (outside k T) s d| ≤ 1 := by
  have h (Z : Move) : law k Z s d ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
    rw [ENNReal.ofReal_one]
    exact probOutput_le_one
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (h _).1 |>.trans (h _).2,
    sub_le_self _ (h _).1 |>.trans (h _).2⟩

theorem unavailable (V : Entries N) (s : Ks) (hs : ¬ Available k V s) :
    1 ≤ failure V s := by
  unfold Available at hs
  push Not at hs
  obtain ⟨u,hu,hr⟩ := hs
  refine le_trans (b := miss (rows V u) s) (by simp [miss,hr]) ?_
  apply Finset.single_le_sum _ (Finset.mem_compl.mpr hu)
  intro u _
  unfold miss
  split <;> norm_num

theorem reading_bound (T : Choice) (V : Entries N) (ha : ∀ s, Avoids k (T s) V)
    (f : view → Bool) (hf : uses g pub f V) :
    error k T (fun x ↦ pure (f x)) ≤ loss k := by
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) (failure_bound V)
  by_cases hs : Available k V s
  · rw [equal k T s _ (covers_of_avoids k _ V (ha s) s hs f hf),sub_self,abs_zero]
    refine Finset.sum_nonneg fun _ _ ↦ ?_
    unfold miss
    split <;> norm_num
  exact (error_unit k T s _).trans (unavailable k V s hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeInterior
