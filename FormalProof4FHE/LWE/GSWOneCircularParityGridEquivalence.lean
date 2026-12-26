import FormalProof4FHE.LWE.GSWOneCircularParityGridParameters

/-! # Equivalence of fresh circular security and a symmetric carry comparison -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeBalance (sign sign_sq sign_xor walk)
open NativeShort (ratio)
open Parity (combine flipBy)

/-! ## The residual comparison changes only a symmetric table of carries -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open NativeCarry (shift each even_weight cancel)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index gadgetBlock)
open GSWQuadraticPreimageGSW
open NativeShort (price)
open NativeHints (translated translate_body as_message)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "T" => (@Finset.univ (Fin (dimension k)) _)
local notation "adv" f:arg => advantage (native k) N pub (fresh k) f
variable {d a : ℕ} (ι : Layout (dimension k) d (a+2))

theorem uniform (F : Ks → ℝ) :
    (𝔼 s, F s) = 𝔼 l, 𝔼 x, F (encode ι l x) := by
  rw [Finset.expect_comm]
  conv_lhs => rw [← Finset.expect_const (ι := Bits d) Finset.univ_nonempty (𝔼 s, F s)]
  exact Finset.expect_congr rfl fun x _ ↦
    (Fintype.expect_equiv (flipBy (code ι x)) _ F (fun l ↦ rfl)).symm

theorem model_shift (l s : Ks) :
    model k ι l s + shift k T (turn k ι l s) = body k T s + upperPart k T s := by
  rw [model,corrected,add_assoc,sub_add_cancel]

noncomputable def residual (f : ViewObserver k) (l s : Ks) :=
  observeBody k f s (model k ι l s + shift k T (turn k ι l s)) -
    observeBody k f s (model k ι l s)

noncomputable def gap (f : ViewObserver k) :=
  |𝔼 l, 𝔼 x, residual k ι f l (encode ι l x)|

noncomputable def error (f : ViewObserver k) :=
  𝔼 l, 𝔼 x, |observeBody k f (encode ι l x) (model k ι l (encode ι l x)) -
    observe k f (encode ι l x) (blank k)|

theorem point (f : ViewObserver k) (l s : Ks) :
    |observe k f s s - observe k f s (blank k) - residual k ι f l s| ≤
      penalty k + |observeBody k f s (model k ι l s) - observe k f s (blank k)| := by
  rw [residual,model_shift,
    show ∀ a b c d : ℝ, a - b - (c - d) = a - c + (d - b) from fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (add_le_add (NativeHints.erase_lower k f T s) le_rfl)

theorem bound (f : ViewObserver k) : |adv f - gap k ι f| ≤ penalty k + error k ι f := by
  rw [NativeHints.advantage_eq,gap,error,uniform k ι]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Bits d) Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ point k ι f l (encode ι l x)

end

/-! ## Binary LWE security of the affine model for every observer -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open NativeCarry (shift each even_weight cancel)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index gadgetBlock)
open GSWQuadraticPreimageGSW
open NativeShort (price)
open NativeHints (translated translate_body as_message)

variable (k : ℕ)
variable {d a : ℕ} (ι : Layout (dimension k) d (a+2))

def Suitable (a : ℕ) (dims : ℕ → ℕ) :=
  ∀ᶠ i in atTop, Room (free i (a+2)) (a+2) (dims (atRoot i))

theorem error_small (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (hp : Suitable a dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Place i a) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) → error i e f ≤ ε i := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2)
  obtain ⟨ε,hε,ht⟩ := NativeLift.stored_at dims hd hl P (Polynomial.C c)
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  filter_upwards [ht,hp,eventually_ge_atTop 2] with i hi hr hk
  intro e f hf
  have hx : (𝔼 l, price (encode e l) (dims (atRoot i))) ≤ (Polynomial.C c).eval i := by
    rw [Polynomial.eval_C]
    exact Finset.expect_le Finset.univ_nonempty fun l _ ↦
      (cost (covered i (by omega)) (by omega) hr e l).trans hc
  obtain ⟨A,v,hz⟩ := model_affine i e hk
  let t := stamp (native i) (publicSamples i) (blank i)
  have h := hi _ _ (encode e) hx
  have ha := h (fun l ↦ (- A l,v l)) (fun _ ↦ f) (fun _ ↦ hf)
  have hb := h (fun _ ↦ t) (fun _ ↦ f) (fun _ ↦ hf)
  refine le_trans ?_ (add_le_add ha hb)
  rw [← Finset.expect_add_distrib,error]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [hz l _ ⟨x,rfl⟩,translate_body,as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem iff_gap (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (hp : Suitable a dims) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (e : ∀ i, Place i a) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (gap i (e i) (f i))) := by
  obtain ⟨ε,hε,ht⟩ := error_small dims hd hl hp P
  have he := negligible_ofReal_add NativeHints.penalty_small hε
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
    filter_upwards [ht] with i hi
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (bound i (e i) (f i))).1,hi (e i) (f i) (hf i)]
  intro h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
  filter_upwards [ht] with i hi
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (bound i (e i) (f i))).2,hi (e i) (f i) (hf i)]

theorem circular_iff (hl : Hard PrecisionGates.twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (place i 2) (f i))) := by
  have h P f hf := iff_gap PrecisionGates.twoWidths PrecisionGates.twoWidths_fits hl
    (a := 2) twoWidths_room P f hf (fun i ↦ place i 2)
  exact ⟨fun b P f hf ↦ (h P f hf).mp (b P f hf),fun b P f hf ↦ (h P f hf).mpr (b P f hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
