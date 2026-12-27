import FormalProof4FHE.LWE.GSWOneCircularSplitKeySecurity

/-! # An average error on the sampled secret and compressed data -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalAverage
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

open DigitPanel (randomize)
open LocalPanels (displaced)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (abs_mean)

/-! ## The mean of a test on the compressed experiment -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Score" => HelperEntropy.Observation k →
  (Fin (dimension k) → ZMod (modulus k)) → Bits (dimension k) → ℝ

noncomputable def mean (d : ℕ) (f : Score) :=
  𝔼 s, expectation (BinaryAux.draw k d) (fun F ↦ 𝔼 u, f (F s) u s)

theorem mean_le (d : ℕ) {f g : Score}
    (h : ∀ X u s, f X u s ≤ g X u s) : mean k d f ≤ mean k d g := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact Mini.Remix.Roll.Wet.supported _ fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦ h _ _ _

theorem mean_add (d : ℕ) (f g : Score) :
    mean k d (fun X u s ↦ f X u s + g X u s) = mean k d f + mean k d g := by
  simp only [mean,Finset.expect_add_distrib,expectation,mul_add,Finset.sum_add_distrib]

theorem uniform (d : ℕ) {f : Score} {δ : ℝ}
    (h : ∀ X u s, f X u s ≤ δ) : mean k d f ≤ δ := by
  refine (mean_le k d (g := fun _ _ _ ↦ δ) h).trans_eq ?_
  simp only [mean,Finset.expect_const Finset.univ_nonempty,expectation_const]

theorem select {r : ℕ} {f : Score} (h : ∀ X u, (∑ s, f X u s ^ 2) ≤ (r:ℝ))
    {J : Type} [Fintype J] (a : (Ks) → J) (v : J → Obs) (u : V) :
    (𝔼 s, |f (v (a s)) u s|) ≤ Real.sqrt (Fintype.card J * ((r:ℝ) / 2^N)) := by
  let b := fun i s ↦ f (v i) u s
  have he (i : J) : (𝔼 s, b i s ^ 2) ≤ (r:ℝ) / 2^N := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
      Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (h (v i) u) (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine (CommonResponse.jensen _).trans ?_
  simpa only [sq_abs] using HintProfile.select a (fun i s ↦ b i s ^ 2) (fun _ _ ↦ sq_nonneg _) he

theorem small (d : ℕ) (hn : reserve k d ≤ N) {f : Score}
    (h : ∀ X u, (∑ s, f X u s ^ 2) ≤ (2:ℝ)^(N-reserve k d)) : mean k d f ≤ Half := by
  obtain ⟨hr,ht⟩ := LocalPanels.price_le k d hn
  let r := 2^(N-reserve k d)
  have hf : ∀ X u, (∑ s, f X u s ^ 2) ≤ (r:ℝ) := by simpa only [r,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (RowColumn.cost k hr ht)
  let g := fun (s : Ks) (X : Obs) ↦ 𝔼 u, f X u s
  let v := fun s ↦ expectation (BinaryAux.draw k d) (fun X ↦ g s (X s))
  refine (Finset.expect_le_expect (fun s _ ↦ le_abs_self (v s))).trans ?_
  refine RowColumn.indexed (L := BinaryAux.Image k d) (BinaryAux.draw k d) v g ?_
    (BinaryAux.draw_short k d) (fun _ ↦ rfl)
  intro a b
  dsimp only [g]
  refine (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ select k hf a b u

end

/-! ## A local error averaged at the sampled secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k

variable (U : Finset (Fin (dimension k)))
local notation "Pay" => HelperEntropy.Observation k → NativeHints.Label k U →
  (Fin (dimension k) → ZMod (modulus k)) → Bits (dimension k) → Bits (dimension k) → ℝ
local notation "Tables" => HelperEntropy.Observation k → NativeHints.Label k U →
  (Fin (dimension k) → ZMod (modulus k)) → Bits (dimension k) →
  Bits (dimension k) → Bits (dimension k) → ℝ

noncomputable def localMean (d : ℕ) (g : Pay) :=
  mean k d (fun X u s ↦ 𝔼 w, g X (record k U s) u w (cut U s))

theorem local_le (d : ℕ) {f g : Pay}
    (h : ∀ X a u w t, f X a u w t ≤ g X a u w t) :
    localMean k U d f ≤ localMean k U d g :=
  mean_le k d fun _ _ _ ↦ Finset.expect_le_expect fun _ _ ↦ h _ _ _ _ _

theorem local_add (d : ℕ) (f g : Pay) :
    localMean k U d (fun X a u w t ↦ f X a u w t + g X a u w t) =
      localMean k U d f + localMean k U d g := by
  unfold localMean
  simp only [Finset.expect_add_distrib,mean_add]

theorem local_uniform (d : ℕ) {f : Pay} {δ : ℝ}
    (h : ∀ X a u w t, f X a u w t ≤ δ) : localMean k U d f ≤ δ :=
  uniform k d fun _ _ _ ↦ Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _ _ _ _ _

def Bounded (d : ℕ) (g : Pay) :=
  ∀ X a u w, (∑ t, g X a u w t ^ 2) ≤ (2:ℝ)^free k d U

theorem exterior (d : ℕ) (hu : reserve k d ≤ U.card) {f : (Label k U) → Ks → ℝ}
    (h : ∀ a, (∑ t, f a t ^ 2) ≤ (2:ℝ)^free k d U) :
    (∑ s, f (record k U s) (cut U s) ^ 2) ≤ (2:ℝ)^(N-reserve k d) := by
  let g : Label k U × (Ks) → ℝ := fun p ↦ f p.1 p.2 ^ 2
  let e := fun s ↦ (record k U s,cut U s)
  have he : (∑ s, g (e s)) ≤ ∑ p, g p := by
    rw [← Finset.sum_image (f := g) (g := e) (PanelBlock.label_inj k U).injOn]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  refine he.trans ?_
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun a _ ↦ h a).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact_mod_cast LocalPanels.account k d U hu

theorem bound (d : ℕ) (hu : reserve k d ≤ U.card) {g : Pay} (h : Bounded k U d g) :
    localMean k U d g ≤ Half := by
  have hn : reserve k d ≤ N := hu.trans (by simpa using U.card_le_univ)
  refine small k d hn fun X u ↦ ?_
  refine (Finset.sum_le_sum fun _ _ ↦ HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun w _ ↦
    exterior k U d hu (f := fun a ↦ g X a u w) fun a ↦ h X a u w

/-- The error is measured on the actual joint draw. Only the approximating
coefficients are subject to the worst-case square bound. -/
def Fits (d : ℕ) (F : Tables) (δ : ℝ) :=
  ∃ g : Pay, Bounded k U d g ∧
    localMean k U d (fun X a u w t ↦ |probe t (F X a u w t)| - g X a u w t) ≤ δ

theorem estimate (d : ℕ) (hu : reserve k d ≤ U.card) {F : Tables} {δ : ℝ}
    (h : Fits k U d F δ) :
    localMean k U d (fun X a u w t ↦ |probe t (F X a u w t)|) ≤ δ + Half := by
  obtain ⟨g,hg,he⟩ := h
  refine le_trans ?_ (add_le_add he (bound k U d hu hg))
  rw [← local_add]
  simp only [sub_add_cancel,le_refl]

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalAverage
