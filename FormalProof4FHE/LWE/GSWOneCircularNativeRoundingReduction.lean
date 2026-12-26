import FormalProof4FHE.LWE.GSWOneCircularNativeRoundingModulus

/-! # A two-way reduction to decisions at smaller modulus -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)

/-! ## Filling the discarded digits with independent uniform data -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Secret k
local notation "Ref" => Batch k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "w" => (width k - GSWOneCircular.cutoff k)
local notation "src" => batch (radixSize k) (dimension k) (count k) w
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "Old" => StoredParity.Circuit.View k → Bool

theorem replug_eq (A X : Ref) :
    replug k A X = A + liftSmall k (shrink k X - shrink k A) := by
  have word (x y : ZMod (modulus k)) :
      splice k x y = y + upWord k (downWord k x - downWord k y) := by
    rw [map_sub,up_splice,up_splice]
    simp only [splice,ZMod.val_zero, Nat.zero_mod,Nat.cast_zero]
    abel
  refine Prod.ext ?_ ?_
  · ext i j
    exact word _ _
  · funext j
    exact word _ _

theorem uniform_replug (F : (Ref) → ℝ) :
    (𝔼 A, 𝔼 X, F (replug k A X)) = 𝔼 X, F X := by
  have h (A : Ref) : (𝔼 X, F (replug k A X)) = 𝔼 Y, F (A + liftSmall k Y) := by
    simp only [replug_eq]
    rw [uniform_down_joint k (fun Y ↦ F (A + liftSmall k (Y - shrink k A)))]
    exact Fintype.expect_equiv (Equiv.subRight (shrink k A)) _ _ fun _ ↦ rfl
  simp_rw [h]
  rw [Finset.expect_comm]
  simp_rw [addRight]
  rw [Finset.expect_const Finset.univ_nonempty]

def fill (F : Old) (A : Ref) : Fn := F ∘ plugView k A ∘ storeSmall k

theorem fill_eq (F : Old) (A X : Ref) :
    fill k F A (shrink k X) = F (save (replug k A X)) := by
  simp only [fill,Function.comp_apply,storeSmall,plugView,unpack,readView_storeTranscript,
    replug_eq]
  have h : shrink k (liftSmall k (shrink k X)) = shrink k X := by
    have h0 : shrink k 0 = 0 := by
      simp [shrink,downMask,downWord]
      rfl
    simpa only [zero_add,h0] using down_shift k 0 (shrink k X)
  rw [h]

theorem fill_gates (F : Old) {r : ℕ} (hf : Builds wire {F} r) (A : Ref) :
    Builds (src) {fill k F A} r := by
  have h := hf.subst (plugView k A)
  unfold pull at h
  rw [Set.image_singleton] at h
  have ht := ((plug_wires k A).series h).subst (storeSmall k)
  unfold pull at ht
  rw [Set.image_singleton] at ht
  exact ((store_small_wires k).series ht).budget (by omega)

theorem low_close (F : Old) (s : Ks) :
    |full k F s - 𝔼 A, full k (fill k F A ∘ readSmall k) s| ≤ penalty k := by
  have bound (G : Old) :
      prob (key s) (G ∘ save) ≤
        (𝔼 A, prob (key s) (fun X ↦ G (save (replug k A X)))) + penalty k := by
    rw [← avg]
    exact average_low k s (fun X ↦ G (save X) = true)
  have he := uniform_replug k (fun X ↦ yes (F (save X)))
  simp only [full, readSmall,unpack, Function.comp_def,readView_storeTranscript,
    fill_eq, Finset.expect_sub_distrib, he, sub_sub_sub_cancel_right]
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (bound F), ?_⟩
  have hn := bound (fun x ↦ !(F x))
  simp only [Function.comp_def,complement,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty] at hn
  linarith

theorem reverse (F : Old) (s : Ks) :
    |full k F s - 𝔼 A, compact k (fill k F A) s| ≤ penalty k + error k := by
  have h := low_close k F s
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [← Finset.expect_sub_distrib]
  exact average_le _ fun A ↦ direct k (fill k F A) s

end

/-! ## Decision security at the reduced modulus -/

section

variable (k : ℕ)
local notation "Ref" => Batch k
local notation "w" => (width k - GSWOneCircular.cutoff k)
local notation "src" => batch (radixSize k) (dimension k) (count k) w
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "Old" => StoredParity.Circuit.View k → Bool

abbrev Input (i : ℕ) := BatchTranscript (ZMod (radixSize i)) (dimension i) (count i)

def wires := (src)

def Secure (G : ∀ i, (Input i → Bool) → ℝ) : Prop :=
  ∀ (P : Polynomial ℕ) (f : ∀ i, Input i → Bool),
    (∀ i, Builds (wires i) {f i} (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal |G i (f i)|)

noncomputable def gap (f : Fn) := 𝔼 s, compact k f s

theorem by_gap (a b : ℝ) : |a| ≤ |b| + |a - b| := by
  simpa only [show b + (a - b) = a by abel] using abs_add_le b (a - b)

theorem dist_down (f : Fn) :
    |freshGap k (f ∘ readSmall k) - gap k f| ≤ error k := by
  rw [fresh_eq,gap,← Finset.expect_sub_distrib]
  exact average_le _ (direct k f)

theorem dist_up (F : Old) :
    ∃ A : Ref, |freshGap k F| ≤ |gap k (fill k F A)| + (penalty k + error k) := by
  obtain ⟨A,ha⟩ := NativeRounding.fix (fun A ↦ gap k (fill k F A))
  refine ⟨A, (by_gap _ _).trans (add_le_add ha ?_)⟩
  rw [fresh_eq]
  unfold gap
  rw [Finset.expect_comm (f := fun A s ↦ compact k (fill k F A) s),← Finset.expect_sub_distrib]
  exact average_le _ (reverse k F)

theorem compact_iff (hl : Hard dimension) : Circular ↔ Secure gap := by
  constructor
  · intro hc P f hf
    let F := fun i ↦ f i ∘ readSmall i
    have hF : Fixed.Circuit.Gates F P := fun i ↦ read_gates i (f i) (hf i)
    have hn := NativeFlip.real_to_ideal hl hc P _ (small_pure hF)
    refine negligible_of_le ?_ (negligible_ofReal_add hn error_small)
    intro i
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ |freshGap i (F i)| + _
    have he := dist_down i (f i)
    rw [abs_sub_comm] at he
    exact (by_gap _ _).trans (add_le_add le_rfl he)
  intro hg P O ho
  have pick (i : ℕ) : ∃ f : Input i → Bool, Builds (wires i) {f} (P.eval i) ∧
      |score (real (native i) (dimension i) (publicSamples i) (fresh i)) (O i) -
        score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (O i)| ≤
      |gap i f| + (penalty i + error i) := by
    obtain ⟨F,hF,hb⟩ := Fixed.Circuit.fix (O i) (ho i)
      (real (native i) (dimension i) (publicSamples i) (fresh i))
      (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i))
    obtain ⟨A,ha⟩ := dist_up i F
    exact ⟨_,fill_gates i F hF A,hb.trans ha⟩
  choose f hf he using pick
  have hn := negligible_ofReal_add (hg P f hf) (negligible_ofReal_add penalty_small error_small)
  refine negligible_of_le ?_ (negligible_ofReal_add hn (NativeFlip.zero_to_ideal hl P O ho))
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold advantage
  exact (abs_sub_le _ _ _).trans (add_le_add (he i) (abs_sub_comm _ _).le)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
