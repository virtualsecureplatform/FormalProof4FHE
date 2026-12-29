import FormalProof4FHE.LWE.GSWOneCircularNeighborPanelsBound

/-! # Averaging the completed panels at a fresh key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NeighborPanels
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FreeSet (aux)
open PrecisionBudget (span)
open FreeSet (amount)
open NativeSketch (centered)
open NativeTag (OnMasks)
open ResponseQuantile (entry)
open LabeledProjection (Simulates)

/-! ## A conditional estimate for completed panels -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "m" => amount k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "L" => span k
local notation "sets" => PositiveSet.sets k
local notation "cap" P:arg => Polynomial.eval k (NativeFixedBody.budget P)
local notation "shiftAt" a:arg s:arg A:arg => IntervalOrder.change k A (a s A)
local notation "loc" a:arg s:arg A:arg b:arg =>
  b + (StoredParity.signal (native k) (publicSamples k) s + IntervalOrder.change k A (a s A))
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "array" =>
  Affine.Body k → Bits (dimension k) → {A // A ∈ PositiveSet.sets k} → PlantedMasks.Mask k → ℝ
local notation "switch" t:arg A:arg => FreshSphere.flip t (Subtype.val A)
local notation "slack" e:arg =>
  (IntervalFifteen.price k e + IntervalBits.loss k (width (FreeSet.index k)))

def Budget (P : Polynomial ℕ) (f : array) :=
  ∀ x t, Available k P (f x t) ∧ Narrow k (f x t)

noncomputable def visit (a : Sgn) (f : array) (b : Y) (s : Ks) (A : Idx) :=
  ShiftedMenus.read k b s (f (loc a s A.val b) (switch s A) A)

noncomputable def gain (a : Sgn) (f : array) (b : Y) (s : Ks) :=
  𝔼 A : Idx, |visit k a f b s A|

theorem turn {U V W' : Type} [Fintype U] [Fintype V] [Fintype W']
    (f : U → V → W' → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y z) = 𝔼 z, 𝔼 y, 𝔼 x, f x y z := by
  rw [Finset.expect_comm]
  conv_lhs =>
    enter [2,y]
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]

theorem mean (hk : FreeSet.Ready k) (hs : 4*m ≤ L)
    {P : Polynomial ℕ} {ε : ℝ} (hc : ∀ D : offer, Mixture wire D (cap P) → Simulates k D ε)
    (a : Sgn) (f : array) (hf : Budget k P f) :
    (𝔼 b, 𝔼 s, gain k a f b s) ≤ N * slack ε := by
  have hh (x : Y) (_ : x ∈ Finset.univ) := Finset.expect_le Finset.univ_nonempty
    (fun t (_ : t ∈ Finset.univ) ↦ point k hk hs hc x t a (f x t) (hf x t).1 (hf x t).2)
  refine le_trans (le_of_eq ?_) (Finset.expect_le Finset.univ_nonempty hh)
  unfold gain
  rw [turn]
  conv_rhs => rw [turn]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  refine Fintype.expect_equiv (FreeSet.move A.val) _ _ fun s ↦ ?_
  let v := sig s + shiftAt a s A.val
  refine Fintype.expect_equiv (Equiv.addRight v) _ _ fun b ↦ ?_
  have he : FreshSphere.flip (FreeSet.move A.val s) A.val = s :=
    (FreeSet.move A.val).symm_apply_apply s
  simp only [he,v,Equiv.coe_addRight,add_sub_cancel_right]
  rfl

end

theorem small (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
    (f : ∀ i, Affine.Body i → Bits (dimension i) →
      ↥(PositiveSet.sets i) → PlantedMasks.Mask i → ℝ)
    (hf : ∀ᶠ i in atTop, Budget i P (f i)) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 b, 𝔼 s, gain i (a i) (f i) b s)) := by
  obtain ⟨ε,he,hc⟩ := LabeledProjection.family hl (NativeFixedBody.budget P)
  refine negligible_of_eventuallyLE ?_ (scaled size
    (negligible_ofReal_add (IntervalFifteen.price_small he) ActiveProducts.loss_small))
  filter_upwards [hf,FreeSet.ready,FreeSet.sparsity 4] with i hh hi hs
  rw [size_eq]
  exact ENNReal.ofReal_le_ofReal (mean i hi hs (hc i) (a i) (f i) hh)

/-! ## Recovering the centered function by signed weights -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sets" => PositiveSet.sets k
local notation "loc" a:arg s:arg A:arg b:arg =>
  b + (StoredParity.signal (native k) (publicSamples k) s + IntervalOrder.change k A (a s A))
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "array" =>
  Affine.Body k → Bits (dimension k) → {A // A ∈ PositiveSet.sets k} → PlantedMasks.Mask k → ℝ
local notation "switch" t:arg A:arg => FreshSphere.flip t (Subtype.val A)

noncomputable def lookup (a : Sgn) (f : array) (b : Y) (s : Ks) (A : Idx) :=
  f (loc a s A.val b) (switch s A) A

def Expansion (Q : ℕ) (F : offer) (a : Sgn) (f : array) (b : Y) (s : Ks) (r : ℝ) :=
  ∃ u : Idx → ℝ, (∀ A, |u A| ≤ Q) ∧ ∀ X, |centered k F (b+sig s) X -
    𝔼 A : Idx, u A * lookup k a f b s A X| ≤ r

theorem recover {Q : ℕ} {F : offer} {a : Sgn} {f : array} {b : Y} {s : Ks} {r : ℝ}
    (hr : 0 ≤ r) (h : Expansion k Q F a f b s r) :
    |entry k F b s s| ≤ (Q:ℝ) * gain k a f b s + r := by
  obtain ⟨u,hu,hf⟩ := h
  let V (A : Idx) (X : Mask) := u A * lookup k a f b s A X
  have he := ShiftedMenus.contraction k b s (centered k F (b+sig s))
    (fun X ↦ 𝔼 A : Idx, V A X) hr hf
  rw [ShiftedMenus.read_cell,ShiftedMenus.read_mean k b s Finset.univ V] at he
  have hm : |𝔼 A, ShiftedMenus.read k b s (V A)| ≤ Q * gain k a f b s := by
    rw [gain,Finset.mul_expect]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun A _ ↦ ?_)
    dsimp only [V]
    rw [ShiftedMenus.read_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hu A) (abs_nonneg _)
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans
    (add_le_add_left hm _)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P U Q : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
    (f : ∀ i, Affine.Body i → Bits (dimension i) →
      ↥(PositiveSet.sets i) → PlantedMasks.Mask i → ℝ)
    (hd : ∀ᶠ i in atTop, Budget i U (f i))
    (r : ∀ i, Affine.Body i → Bits (dimension i) → ℝ)
    (hr : ∀ᶠ i in atTop, ∀ b s, 0 ≤ r i b s)
    (h : ∀ᶠ i in atTop, ∀ b s, Expansion i (Q.eval i) (F i) (a i) (f i) b s (r i b s))
    (hn : negligible (fun i ↦ ENNReal.ofReal (𝔼 b, 𝔼 s, r i b s))) :
    DigitSlice.Secure noise F := by
  refine (ResponseQuantile.comparison hl P F hf).mpr
    (negligible_of_eventuallyLE ?_ (negligible_ofReal_add (scaled Q (small hl U a f hd)) hn))
  filter_upwards [hr,h] with i hi hh
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine le_trans ?_ (recover i (hi b s) (hh b s))
  unfold ResponseQuantile.rare
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

end FormalProof4FHE.LWE.GSWOneCircular.NeighborPanels
