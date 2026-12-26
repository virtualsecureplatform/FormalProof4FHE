import FormalProof4FHE.LWE.GSWOneCircularNativeJointMasks

/-! # Fresh GSW with joint measurements of the mask matrix -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeJoint
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit

open NativeHints (record reserve)
open NativeSketch (centered total)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## A security bound with response-dependent exceptional sets -/

section

variable (k : ℕ)
variable (T : Finset (Fin (dimension k)))
open NativeSketch (residual)
open NativeList (loss)
open NativeTag (OnMasks)

theorem rare {n : ℕ} (hk : k ≤ n) (E : Finset (Bits n)) (h : E.card ≤ 2^(n-k)) :
    (𝔼 s, if s ∈ E then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  have hs : E.card * 2^k ≤ 2^n := by
    refine (Nat.mul_le_mul_right _ h).trans_eq ?_
    rw [← pow_add,Nat.sub_add_cancel hk]
  rw [Finset.expect_eq_sum_div_card,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.card_univ]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hs

open NativeFixedBody (test fixed)

theorem per_body (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Fin (dimension i)) (f : ViewObserver i),
        OnMasks i f (P.eval i) → ∀ C b, Described i f C b →
          (𝔼 s, loss i p f C s b) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := NativeHints.stored_bound hl (NativeFixedBody.budget P)
  refine ⟨fun i ↦ ε i + (1/2)^i,
    negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible,?_⟩
  filter_upwards [h,NativeSketch.room] with i hi hr
  intro p f hf C b hb
  obtain ⟨E,hE,L,_,hL,a,A,v,hv⟩ := hb
  obtain ⟨g,y,hg,hy⟩ := hf b
  have ht := hi L hL a (fun l ↦ (-A l,v l)) (fun _ ↦ test i p b y g)
    (fun _ ↦ NativeFixedBody.gates i P g hg p b y)
  have hk : i ≤ dimension i := by unfold reserve at hr; omega
  refine le_trans ?_ (add_le_add ht (rare i hk E hE))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  by_cases hs : s ∈ E
  · rw [ite_eq_left hs]
    exact (NativeList.range i p f C s b).2.trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [ite_eq_right hs,add_zero,loss,hv s hs p,NativeTag.change_test i p f g s _ _ _ _ hy]
  unfold NativeSketch.residual NativeFixedBody.fixed
  rw [NativeHints.translate_body,NativeFixedBody.ideal_eq]

theorem mean (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (f : ViewObserver i), OnMasks i f (P.eval i) →
        ∀ C, (∀ b, Described i f C b) → total i f C ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := per_body hl P
  refine ⟨_,scaled size hε,?_⟩
  filter_upwards [h] with i hi
  intro f hf C hc
  refine (NativeList.gather i f C).trans ?_
  rw [size_eq]
  have hp (p : Fin (dimension i)) (_ : p ∈ Finset.univ) :
      (𝔼 s, 𝔼 b, loss i p f C s b) ≤ ε i := by
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun b _ ↦ hi p f hf C b (hc b)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hp

end

/-! ## Joint additive measurements selected after seeing all responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
variable (T : Finset (Fin (dimension k)))
local notation "Rows" => Fin (dimension k) → (space k T)
open NativeSketch (residual)
open NativeList (loss)
open NativeTag (OnMasks)

/-- The observer may use every response to choose the block and any
subgroup of translations. The index counts only its measurements of
the directions supported on that block. -/
def Fits (f : ViewObserver k) :=
  ∀ b, ∃ (J : Finset Pos) (H : AddSubgroup (Fin N → space k J)) (r : ℕ),
    reserve k + r + k ≤ J.card ∧ H.index ≤ 2^(r*(N-k+1)) ∧ Invisible k J f b H

theorem room : ∀ᶠ i in atTop, dimension i+1 ≤ 2^i := by
  let B : Polynomial ℕ := 2*(Polynomial.X+1)^5+1
  filter_upwards [eventually_polynomial_lt B] with i hi
  rw [Correction.Worst.Padding.dim_formula]
  simpa only [B,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one] using hi.le

theorem described (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (hc : ∀ᶠ i in atTop, ∀ b, Described i (f i)
      (StoredParity.signal (native i) (publicSamples i)) b) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,h⟩ := mean hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε hε)
  filter_upwards [hf,hc,h,NativeSketch.room] with i hi he hu hr
  apply ENNReal.ofReal_le_ofReal
  refine (NativeHints.actual_le _ _).trans ((NativeTag.comparison _ _).trans ?_)
  exact add_le_add (hu _ hi _ he) (hu _ hi _ (zero_description i hr _))

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (hc : ∀ᶠ i in atTop, Fits i (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply described hl P f hf
  filter_upwards [hc,room] with i hi hx
  intro b
  obtain ⟨J,H,r,hr,hH,h⟩ := hi b
  exact description i J hx _ b H h hr hH

/-- An arbitrary additive measurement of all masks, in addition to the
unrestricted dependence on masks modulo the correction directions. -/
def Reads (f : ViewObserver k) (b : Body) {Y : Type} [AddCommGroup Y] (L : Mask →+ Y) :=
  ∀ (A : Mask) (X : Rows), L (mask k T X) = 0 →
    NativeHints.response k f (A + mask k T X) b = NativeHints.response k f A b

theorem measured (f : ViewObserver k) (b : Body) {Y : Type} [AddCommGroup Y] (L : Mask →+ Y)
    (hr : Reads k T f b L) : Invisible k T f b (L.comp (mask k T)).ker := by
  intro X hX A
  unfold NativeSketch.centered
  rw [hr A X hX]

def bits := (N - (reserve k + k)) * (N-k+1)

def Joint (f : ViewObserver k) :=
  ∀ b, ∃ (Y : Type) (_ : AddCommGroup Y) (L : Mask →+ Y),
    Nat.card (L.comp (mask k Finset.univ)).range ≤ 2^(bits k) ∧ Reads k Finset.univ f b L

theorem joint_fits (hr : 2*(reserve k + reserve k) ≤ N) (f : ViewObserver k)
    (h : Joint k f) : Fits k f := by
  intro b
  obtain ⟨Y,_,L,hL,h⟩ := h b
  refine ⟨Finset.univ,_,N - (reserve k + k),?_,?_,measured k _ f b L h⟩
  · rw [Finset.card_univ,Fintype.card_fin]
    unfold reserve at *
    omega
  rw [AddSubgroup.index_ker]
  exact hL

theorem bits_lower (hr : 2*(reserve k + reserve k) ≤ N) : N*N ≤ 4 * bits k := by
  have h₁ : N ≤ 2*(N - (reserve k + k)) := by unfold reserve at *; omega
  have h₂ : N ≤ 2*(N-k+1) := by unfold reserve at *; omega
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by unfold bits; ring)

theorem joint (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (hc : ∀ᶠ i in atTop, Joint i (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply family hl P f (Eventually.of_forall fun i ↦ NativeTag.onMasks i _ (hf i))
  filter_upwards [hc,NativeBand.block_room] with i hi hr
  exact joint_fits i hr _ hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeJoint
