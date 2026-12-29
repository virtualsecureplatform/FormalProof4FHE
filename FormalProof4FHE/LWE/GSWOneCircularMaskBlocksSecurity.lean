import FormalProof4FHE.LWE.GSWOneCircularMaskBlocksPieces

/-! # Security with efficiently identified variable blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskBlocks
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
open NativeSketch (centered)
open NativeFixedBody (test)

open BlockExpansion (Realized)
open NativeHints (response)

/-! ## Gating a centered test by a mask-dependent decision -/

section
variable (k : ℕ)
local notation "d" => aux k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Mask" => PlantedMasks.Mask k
local notation "Rule" => PlantedMasks.Mask k → Affine.Body k → Finset (Fin (dimension k))

def Guard (B : Rule) (b : ℕ) :=
  ∀ y T, ∃ D : offer, Mixture wire D b ∧
    ∀ X, response k D X y = if B X y = T then 1 else 0

theorem realize (P U : Polynomial ℕ) {F : offer} {B : Rule}
    (hf : Mixture wire F (P.eval k)) (hg : Guard k B (U.eval k)) (y : Y) (T : Rows) :
    Realized k (P+U+1) (piece k F B y T) := by
  obtain ⟨D,hd,h⟩ := hg y T
  have he (X : Mask) : response k (NativeOrbit.jointly F D) X y = value k F B y T X := by
    have ha : response k (NativeOrbit.jointly F D) X y =
        response k F X y * response k D X y := NativeOrbit.agree _ _ _
    rw [ha,h,value]
    split <;> simp
  refine ⟨NativeOrbit.jointly F D,y,?_,?_⟩
  · rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one]
    exact NativeOrbit.jointly_size hf hd
  funext X
  simp only [centered, NativeFixedBody.uniform, piece, he]

theorem room {F : offer} {B : Rule} (hs : Preserves k F B) {y : Y} {T : Rows}
    (h : piece k F B y T ≠ 0) : d ≤ T.card := by
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp (used k h)
  exact (hs X y (Finset.mem_filter.mp hX).2).1

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P U Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (B : ∀ i, PlantedMasks.Mask i → Affine.Body i → Finset (Fin (dimension i)))
    (hg : ∀ᶠ i in atTop, Guard i (B i) (U.eval i))
    (hs : ∀ᶠ i in atTop, Preserves i (F i) (B i))
    (hv : ∀ᶠ i in atTop, (𝔼 y, ((choices i (F i) (B i) y).card : ℝ)) ≤ Q.eval i) :
    DigitSlice.Secure noise F := by
  refine BlockExpansion.split hl P (P+U+1) Q F
    (Eventually.of_forall fun i ↦ NativeTag.onMasks i _ (hf i)) (fun i ↦ piece i (F i) (B i))
    (hs.mono fun i hi ↦ stable i hi) ?_ ?_
  · filter_upwards [hg,hs] with i hi h y T ht
    exact ⟨room i h ht,realize i P U (hf i) hi y T⟩
  filter_upwards [hv] with i hi
  exact le_trans (Finset.expect_le_expect fun y _ ↦ Nat.cast_le.mpr (count_used i _ _ y)) hi

/-! ## Testing the block one vertex at a time -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Rule" => PlantedMasks.Mask k → Affine.Body k → Finset (Fin (dimension k))

def BitsAt (B : Rule) (b : ℕ) :=
  ∀ y i, ∃ D : offer, Mixture wire D b ∧
    ∀ X, response k D X y = if i ∈ B X y then 1 else 0

theorem same_bit {B : Rule} {b : ℕ} (hg : BitsAt k B b) (y : Y) (i : I) (T : Rows) :
    ∃ D : offer, Mixture wire D (b+1) ∧
      ∀ X, response k D X y = if (i ∈ B X y ↔ i ∈ T) then 1 else 0 := by
  obtain ⟨D,hd,h⟩ := hg y i
  by_cases hi : i ∈ T
  · refine ⟨_,NativeOrbit.jointly_size hd (ShiftBounds.constant k true 0),fun X ↦ ?_⟩
    have he : response k (NativeOrbit.jointly D (ShiftBounds.below k true)) X y =
        response k D X y * response k (ShiftBounds.below k true) X y :=
      NativeOrbit.agree _ _ _
    have ho : response k (ShiftBounds.below k true) X y = 1 := by simp [response,ShiftBounds.below]
    rw [he,ho,h]
    simp [hi]
  refine ⟨StablePairs.inverse k D,NativeReserve.invert hd,fun X ↦ ?_⟩
  have he : response k (StablePairs.inverse k D) X y = 1 - response k D X y :=
    StablePairs.reverse k D (X,y)
  rw [he,h]
  by_cases ht : i ∈ B X y <;> simp [ht,hi]

theorem together {B : Rule} {b : ℕ} (hg : BitsAt k B b) (y : Y) (T V : Rows) :
    ∃ D : offer, Mixture wire D (V.card*(b+2)) ∧
      ∀ X, response k D X y = if (∀ i ∈ V, i ∈ B X y ↔ i ∈ T) then 1 else 0 := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨_,ShiftBounds.constant k true _,fun X ↦ ?_⟩
    simp [response,ShiftBounds.below]
  | @insert i V hi ih =>
    obtain ⟨D,hd,h⟩ := ih
    obtain ⟨E,he,u⟩ := same_bit k hg y i T
    refine ⟨NativeOrbit.jointly D E,?_,fun X ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hi,show (V.card + 1)*(b+2) = V.card*(b+2)+(b+1)+1
        by ring]
      exact NativeOrbit.jointly_size hd he
    have ha : response k (NativeOrbit.jointly D E) X y =
        response k D X y * response k E X y := NativeOrbit.agree _ _ _
    rw [ha,h,u]
    by_cases hp : (i ∈ B X y ↔ i ∈ T) <;> simp [hp]

theorem guard {B : Rule} {b : ℕ} (hg : BitsAt k B b) : Guard k B (N*(b+2)) := by
  intro y T
  obtain ⟨D,hd,h⟩ := together k hg y T Finset.univ
  refine ⟨D,by simpa using hd,fun X ↦ ?_⟩
  simpa only [Finset.mem_univ, forall_const, ← Finset.ext_iff] using h X

end

theorem by_bits (hl : OuterLWE.Secure FreeSet.index aux)
    (P U Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (B : ∀ i, PlantedMasks.Mask i → Affine.Body i → Finset (Fin (dimension i)))
    (hg : ∀ᶠ i in atTop, BitsAt i (B i) (U.eval i))
    (hs : ∀ᶠ i in atTop, Preserves i (F i) (B i))
    (hv : ∀ᶠ i in atTop, (𝔼 y, ((choices i (F i) (B i) y).card : ℝ)) ≤ Q.eval i) :
    DigitSlice.Secure noise F := by
  apply secure hl P (size*(U+2)) Q F hf B _ hs hv
  filter_upwards [hg] with i hi
  simpa only [Polynomial.eval_mul, size_eq, Polynomial.eval_add, Polynomial.eval_ofNat] using
    guard i hi

end FormalProof4FHE.LWE.GSWOneCircular.MaskBlocks
