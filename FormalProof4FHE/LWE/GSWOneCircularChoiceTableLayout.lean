import FormalProof4FHE.LWE.GSWOneCircularBareTriangleTransfer

/-! # Transfer from an independent symbol in each block -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ChoiceTable

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Extrapolate (score)
open BoundedMoment
open StoredParity.Circuit (Circular)
open TFHE.NoiseBounds GSWQuadraticPreimageGSW
open NativeBias (uniform_average iid_average)
open HelperEntropy (padding modulus_split high)
open Recycle (encode rows)
open NativeTriangle (realCost correction reader raiseBatch compiled_bound)
open PrecisionGates (twoWidths twoWidths_fits)

open NativeTriangle (DimFamily)
open BareTriangle (Ready Secure gap observer)
open BlockChoice (Draw cells countAt)
open HiddenPositions (Enough)
open FreshSphere (order)

/-! ## Moving a sparse support into the original binary key -/

section

variable {d n o : ℕ} (e : Fin d ⊕ Fin o ≃ Fin n)

def inside : Fin d ↪ Fin n :=
  ⟨fun i ↦ e (.inl i),e.injective.comp Sum.inl_injective⟩

theorem padded (U : Finset (Fin d)) :
    Core.pad e (SparseFlip.indicator U) = SparseFlip.indicator (U.map (inside e)) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;>
    simp [Core.pad,Restriction.join,SparseFlip.indicator,Finset.mem_map,inside]

end

section

variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)]
variable (X : ∀ i, S i → Bits (m.len i))

theorem ready (h : ∀ᶠ i in atTop, Nonempty (S i) ∧ ∃ (j : ℕ)
    (U : S i → Finset (Fin (m.len i))), (∀ x, (U x).card ≤ j) ∧
    Function.Injective U ∧ Enough i (twoWidths (atRoot i)) j (Fintype.card (S i)) 1 ∧
    ∀ x, X i x = SparseFlip.indicator (U x)) : Ready m X := by
  filter_upwards [h] with i hi
  obtain ⟨hn,j,U,hj,hu,hv,he⟩ := hi
  let f := inside (NativeTriangle.split m i)
  refine ⟨hn,j,fun x ↦ (U x).map f,⟨?_,?_,hv⟩,fun x ↦ ?_⟩
  · intro x
    rw [Finset.card_map]
    exact hj x
  · exact (Finset.map_injective f).comp hu
  · rw [he,padded]

def length (r : ℕ → ℕ) : DimFamily where
  len i := max (NativeTriangle.dim i) (min (dimension i) (r i))
  upper _ := max_le (min_le_left _ _) (min_le_left _ _)
  lower _ _ := le_max_left _ _

theorem exact_length {r : ℕ → ℕ} {i : ℕ}
    (hl : NativeTriangle.dim i ≤ r i) (hh : r i ≤ dimension i) :
    (length r).len i = r i := by
  exact (congrArg _ (min_eq_right hh)).trans (max_eq_right hl)

end

/-! ## A table indexed only by the block cells -/

section

def area (l k : ℕ) := countAt k l * cells k l

def blocks (l : ℕ) := length (area l)

abbrev Input (l k : ℕ) := Draw (countAt k l) (cells k l)

theorem minimum (k : ℕ) (hk : atRoot k ≤ k) :
    NativeTriangle.dim k ≤ 6*(k+1) := by
  rw [NativeTriangle.dim_eq k hk]
  unfold scale
  omega

theorem size_bound (k l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (hk : 4 ≤ k)
    (hm : atRoot k ≤ k) :
    (blocks l).len k = area l k := by
  refine exact_length ?_ (BlockChoice.fits k l (by omega) hl ht)
  have hb : l ≤ cells k l := (show l ≤ k+1 by omega).trans
    (by simpa only [pow_one,cells] using Nat.pow_le_pow_right (by omega : 0 < k+1) hl)
  refine (minimum k hm).trans ((BlockChoice.groups k l hl).1.trans ?_)
  rw [mul_comm l]
  exact Nat.mul_le_mul_left _ hb

def key (l k : ℕ) : Input l k → Bits ((blocks l).len k) :=
  if h : area l k ≤ (blocks l).len k then
    BlockChoice.secret (BlockChoice.place h)
  else fun _ _ ↦ false

theorem key_eq {k l : ℕ} (h : area l k ≤ (blocks l).len k) :
    key l k = BlockChoice.secret (BlockChoice.place h) := by
  rw [key,dite_eq_left h]

theorem admissible (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) :
    Ready (blocks l) (key l) := by
  apply ready
  filter_upwards [BlockChoice.ready,smaller] with i hi hm
  have hb := (size_bound i l hl ht (by omega) hm).symm.le
  have : NeZero (cells i l) := ⟨by unfold cells; positivity⟩
  let f : Fin (countAt i l) × Fin (cells i l) ↪ Fin ((blocks l).len i) := BlockChoice.place hb
  refine ⟨inferInstance,countAt i l,BlockChoice.support f,
    fun x ↦ (BlockChoice.size _ x).le,BlockChoice.injective _,?_,?_⟩
  · rw [BlockChoice.volume]
    exact BlockChoice.enough i _ _ hi.1 hi.2 (BlockChoice.groups i l hl).2
      (BlockChoice.volume_bound i l hl) Nat.one_le_two_pow
  · rw [key_eq hb]
    exact fun _ ↦ rfl

theorem circular_iff (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        (gap (blocks l) i (key l i) (observer (blocks l) i (D i)))) :=
  BareTriangle.circular_iff _ _ h (admissible l hl ht)

theorem sufficient (l : ℕ) (hl : 1 ≤ l) (ht : l ≤ 4) (h : Hard twoWidths)
    (hs : Secure (blocks l) (key l)) : Circular :=
  BareTriangle.sufficient _ _ h (admissible l hl ht) hs

theorem square (k : ℕ) : area 1 k = 6*(k+1)^2 := by
  unfold area countAt cells
  rw [Nat.add_sub_cancel,Nat.div_one,pow_one]
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.ChoiceTable
