import FormalProof4FHE.LWE.GSWOneCircularNeighborPanelsComparison

/-! # Using an arbitrary fraction of rows -/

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
open FreeSet (aux)
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeHints (response)

section
variable {S : Type} [Fintype S] [Nonempty S] {U : Type}

theorem restrict {Q : ℕ} (T : Finset S) (ht : Fintype.card S ≤ Q * T.card)
    (f : U → ℝ) (d : S → U → ℝ) {r : ℝ}
    (h : ∀ i ∈ T, ∃ v : ℝ, |v| ≤ 1 ∧ ∀ X, |f X - v * d i X| ≤ r) :
    ∃ v : S → ℝ, (∀ i, |v i| ≤ Q) ∧ ∀ X, |f X - 𝔼 i, v i * d i X| ≤ r := by
  have hn := Fintype.card_pos (α := S)
  have ht' : 0 < T.card := Nat.pos_of_ne_zero fun h ↦ by rw [h,mul_zero] at ht; omega
  have hr : (0:ℝ) < T.card := by exact_mod_cast ht'
  have hu : (0:ℝ) < Fintype.card S := by exact_mod_cast hn
  let a := (Fintype.card S:ℝ) / T.card
  have ha : 0 ≤ a := div_nonneg hu.le hr.le
  have he : a ≤ Q := (div_le_iff₀ hr).mpr (by exact_mod_cast ht)
  choose! u hb hf using h
  refine ⟨fun i ↦ if i ∈ T then a * u i else 0,fun i ↦ ?_,fun X ↦ ?_⟩
  · dsimp only
    split
    · rename_i hi
      rw [abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_right ha (hb i hi)).trans he
    rw [abs_zero]
    exact Nat.cast_nonneg _
  have hw : (𝔼 i, (if i ∈ T then a * u i else 0) * d i X) =
      𝔼 i ∈ T, u i * d i X := by
    simp only [Finset.card_univ,ite_mul,zero_mul,mul_assoc,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum,Finset.expect_eq_sum_div_card]
    unfold a
    field_simp
  rw [hw,← Finset.expect_const (Finset.card_pos.mp ht') (f X),← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le (Finset.card_pos.mp ht')
    fun i hi ↦ hf i hi X)

end

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sets" => PositiveSet.sets k
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "array" =>
  Affine.Body k → Bits (dimension k) → {A // A ∈ PositiveSet.sets k} → PlantedMasks.Mask k → ℝ

/-- At the original base, any inverse-polynomial fraction can be used.
The choices and the scalar for a row may use the whole secret. -/
def Enough (Q : ℕ) (F : offer) (a : Sgn) (f : array) (b : Y) (s : Ks) (r : ℝ) :=
  ∃ T : Finset Idx, Fintype.card Idx ≤ Q * T.card ∧
    ∀ A ∈ T, ∃ v : ℝ, |v| ≤ 1 ∧
      ∀ X, |centered k F (b+sig s) X - v * lookup k a f b s A X| ≤ r

theorem centered_unit (F : offer) (x : Y) (X : Mask) :
    |centered k F x X| ≤ 1 := by
  have h (Z : Mask) : response k F Z x ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have hu (Z : Mask) : 0 ≤ response k F Z x := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (Finset.expect_nonneg fun Z _ ↦ hu Z)).trans (h X),
      (sub_le_self _ (hu X)).trans (Finset.expect_le Finset.univ_nonempty fun Z _ ↦ h Z)⟩

theorem choose (hk : FreeSet.Ready k) {Q : ℕ} {F : offer} {a : Sgn}
    {f : array} {b : Y} {s : Ks} {r : ℝ}
    (h : Enough k Q F a f b s r ∨ 1 ≤ r) : Expansion k Q F a f b s r := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  rcases h with ⟨T,ht,hh⟩ | h
  · exact restrict T ht (centered k F (b+sig s)) (lookup k a f b s) hh
  refine ⟨fun _ ↦ 0,by simp,fun X ↦ ?_⟩
  simpa using (centered_unit k F (b+sig s) X).trans h

end

theorem partial_rows (hl : OuterLWE.Secure FreeSet.index aux) (P U Q : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
    (f : ∀ i, Affine.Body i → Bits (dimension i) →
      ↥(PositiveSet.sets i) → PlantedMasks.Mask i → ℝ)
    (hd : ∀ᶠ i in atTop, Budget i U (f i))
    (r : ∀ i, Affine.Body i → Bits (dimension i) → ℝ)
    (hr : ∀ᶠ i in atTop, ∀ b s, 0 ≤ r i b s)
    (h : ∀ᶠ i in atTop, ∀ b s, Enough i (Q.eval i) (F i) (a i) (f i) b s (r i b s) ∨ 1 ≤ r i b s)
    (hn : negligible (fun i ↦ ENNReal.ofReal (𝔼 b, 𝔼 s, r i b s))) :
    DigitSlice.Secure noise F := by
  refine secure hl P U Q F hf a f hd r hr ?_ hn
  filter_upwards [h,FreeSet.ready] with i hi hk
  exact fun b s ↦ choose i hk (hi b s)

end FormalProof4FHE.LWE.GSWOneCircular.NeighborPanels
