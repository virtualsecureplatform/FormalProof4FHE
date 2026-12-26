import FormalProof4FHE.LWE.GSWOneCircularPairedGadgetSecurity
import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeScaleSecurity

/-! # Mask translations chosen separately for each body -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DisplacedBlocks

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small Mixture)
open StoredParity.Circuit
open NativeHints (response)
open NativeFixedBody (test uniform patch)
open NativeTag (OnMasks)
open NativeSketch (centered)
open NativeBlock (Apart Consistent Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalDepth (change_test costAt residue translate total collect comparison)
open Tangent.Clique.Direct.Reorder.Block (cubic)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

/-- Equality of two translated acceptance functions at a fixed body. -/
def Same (f : ViewObserver k) (b : Body) (u v : Mask) :=
  ∀ A, response k f (A + u) b = response k f (A + v) b

/-- The table of translations can be chosen separately for each body.
On each cell of the partition only the number of distinct functions matters. -/
def Covered (d m : ℕ) (f : ViewObserver k) (C : Phase) (b : Body) :=
  ∃ (U : Ks → Cells) (R : Ks → Mask),
    Consistent U ∧ (∀ s, d ≤ (U s).card) ∧
    (∀ s, binaryEmbed s ᵥ* (-R s) = C s) ∧
    ∀ s, ∃ L : Finset Mask, L.card ≤ m ∧
      ∀ t, Apart (U s) s t → ∃ r ∈ L, Same k f b (R t) r

theorem fixed_row (p : Pos) (f g : ViewObserver k) (b y : Body)
    (h : centered k f b = centered k g y) (u v : Mask) (hu : Same k f b u v) :
    NativeBlock.row k (NativeResize.query k (test k p b y g) (u,0)) =
      NativeBlock.row k (NativeResize.query k (test k p b y g) (v,0)) := by
  funext X
  rcases X with ⟨A,z⟩
  have hc : centered k f b (A + patch k p (b-z) + u) =
      centered k f b (A + patch k p (b-z) + v) := by
    unfold centered
    rw [hu]
  rw [h] at hc
  unfold centered at hc
  simp only [NativeBlock.row,NativeResize.query,Prod.mk_add_mk,add_zero,
    NativeFixedBody.test_save]
  rw [add_right_comm A u,add_right_comm A v]
  exact sub_left_inj.mp hc

variable (χ : ProbComp (ZMod (modulus k)))

theorem per_body (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) m δ) (hδ : 0 ≤ δ)
    (p : Pos) (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (C : Phase)
    (b : Body) (h : Covered k d m f C b) :
    (𝔼 s, costAt k χ p f C (fun _ ↦ Equiv.refl _) b s) ≤ δ := by
  obtain ⟨U,R,hU,hd,hR,hl⟩ := h
  obtain ⟨g,y,hg,hc⟩ := hf b
  let F := fun a : Mask ↦ NativeResize.query k (test k p b y g) (a,0)
  have hb (s : Ks) : Mixture (HelperEntropy.signals k) (F (R s)) (Cost P) :=
    NativeResize.query_gate k _ _ (NativeFixedBody.gates k P _ hg p b _) _
  have hm (s : Ks) : NativeBlock.Few k (fun t ↦ F (R t)) (U s) s m := by
    obtain ⟨L,hL,hℓ⟩ := hl s
    refine ⟨L.image (fun r ↦ NativeBlock.row k (F r)),Finset.card_image_le.trans hL,?_⟩
    intro t ht
    obtain ⟨r,hr,he⟩ := hℓ t ht
    exact Finset.mem_image.mpr ⟨r,hr,(fixed_row k p f g b y hc _ _ he).symm⟩
  have hz (s : Ks) : NativeBlock.shortfall k d (U s) = 0 := ite_eq_right (not_lt.mpr (hd s))
  have hd' := NativeBlock.priced k χ hp hδ _ hb U hU hm
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hd'
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hd'
  intro s _
  unfold costAt
  rw [Equiv.refl_apply,add_sub_cancel_right,change_test k χ p f g s _ b b y hc]
  rw [← hR s,← add_zero (binaryEmbed s ᵥ* (-R s))]
  simp only [NativeBlock.loss,F,NativeResize.query_fair,NativeFixedBody.ideal_eq,residue,
    ← translate,neg_neg]

theorem mean (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) m δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : OnMasks k f (P.eval k)) (C : Phase)
    (h : ∀ b, Covered k d m f C b) :
    total k χ f C ≤ (N:ℝ)*δ := by
  refine (collect k χ f C (fun _ ↦ Equiv.refl _)).trans ?_
  have hx (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, costAt k χ p f C (fun _ ↦ Equiv.refl _) b s) ≤ δ := by
    exact Finset.expect_le Finset.univ_nonempty fun b _ ↦ per_body k χ P hp hδ p f hf C b (h b)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hx

theorem zero {d m : ℕ} (f : ViewObserver k) (C : Phase) (b : Body)
    (h : Covered k d m f C b) : Covered k d m f (fun _ ↦ 0) b := by
  obtain ⟨U,R,hU,hd,_,hl⟩ := h
  refine ⟨U,fun _ ↦ 0,hU,hd,fun _ ↦ by simp,?_⟩
  intro s
  obtain ⟨L,hL,hw⟩ := hl s
  obtain ⟨r,hr,_⟩ := hw s (fun _ _ ↦ rfl)
  refine ⟨{0},?_,fun _ _ ↦ ⟨0,Finset.mem_singleton_self _,fun _ ↦ rfl⟩⟩
  rw [Finset.card_singleton]
  exact le_trans (Finset.card_pos.mpr ⟨r,hr⟩) hL

theorem bound (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Cost P) m δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : OnMasks k f (P.eval k))
    (h : ∀ b, Covered k d m f Q b) :
    advantage (native k) N (publicSamples k) χ f ≤ (N:ℝ)*δ + (N:ℝ)*δ :=
  (comparison k χ f).trans (add_le_add (mean k χ P hp hδ f hf Q h)
    (mean k χ P hp hδ f hf _ fun b ↦ zero k f Q b (h b)))

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def Priced (χ : ∀ i, ProbComp (ZMod (modulus i))) (D : ℕ → ℕ) :=
  ∀ P J : Polynomial ℕ, ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, 0 ≤ ε i ∧ Price i (χ i) (D i) (P.eval i) (J.eval i) (ε i)

theorem secure {χ : ∀ i, ProbComp (ZMod (modulus i))} {D : ℕ → ℕ}
    (hp : Priced χ D) (P J : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : ∀ᶠ i in atTop, OnMasks i (f i) (P.eval i))
    (hc : ∀ᶠ i in atTop, ∀ b, Covered i (D i) (J.eval i) (f i)
      (StoredParity.signal (native i) (publicSamples i)) b) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (χ i) (f i))) := by
  obtain ⟨ε,hε,h⟩ := hp (queryPoly (NativeFixedBody.budget P)) J
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*ε i)) := by
    simpa only [size_eq] using scaled size hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [hf,hc,h] with i fi ci hi
  exact ENNReal.ofReal_le_ofReal (bound i (χ i) P hi.2 hi.1 (f i) fi ci)

theorem native_price (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) :
    Priced fresh (fun i ↦ d (atRoot i)) := NativeScale.pricing d hd hl

theorem interval_price {D : ℕ → ℕ} (h : IntervalDepth.Valid D) :
    Priced IntervalCover.noise D := h.priced

end FormalProof4FHE.LWE.GSWOneCircular.DisplacedBlocks
