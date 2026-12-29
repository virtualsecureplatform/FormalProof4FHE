import FormalProof4FHE.LWE.GSWOneCircularBlockExpansionSecurity

/-! # Stable components indexed by the omitted block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskBlocks
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open NativeSketch (centered)

open BlockExpansion (active Split)
open NativeHints (response)

section
variable (k : ℕ)
local notation "d" => aux k
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Mask" => PlantedMasks.Mask k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "Rule" => PlantedMasks.Mask k → Affine.Body k → Finset (Fin (dimension k))
local notation "same" T:arg y:arg z:arg => ResponseCovers.Agrees k (Tᶜ) y z

def Preserves (F : offer) (B : Rule) :=
  ∀ X y, response k F X y ≠ 0 →
    d ≤ (B X y).card ∧ ∀ z, same (B X y) z y →
      B X z = B X y ∧ response k F X z = response k F X y

noncomputable def choices (F : offer) (B : Rule) (y : Y) : Finset Rows :=
  (Finset.univ.filter fun X ↦ response k F X y ≠ 0).image fun X ↦ B X y

noncomputable def value (F : offer) (B : Rule) (y : Y) (T : Rows) (X : Mask) :=
  if B X y = T then response k F X y else 0

noncomputable def piece (F : offer) (B : Rule) (y : Y) (T : Rows) (X : Mask) :=
  value k F B y T X - 𝔼 Z, value k F B y T Z

theorem decompose (F : offer) (B : Rule) (y : Y) (X : Mask) :
    centered k F y X = ∑ T, piece k F B y T X := by
  simp only [centered, NativeFixedBody.uniform, piece, Finset.sum_sub_distrib,
    ← Finset.expect_sum_comm, value, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem restore {F : offer} {B : Rule} (hs : Preserves k F B) {T : Rows} {z y : Y} (hz : same T z y)
    (X : Mask) (h : value k F B y T X ≠ 0) :
    value k F B z T X = value k F B y T X := by
  unfold value at h ⊢
  split at h
  · rename_i he
    subst T
    obtain ⟨hb,hr⟩ := (hs X y h).2 z hz
    simp [hb,hr]
  · contradiction

theorem congruent {F : offer} {B : Rule} (hs : Preserves k F B) {T : Rows} {z y : Y} (hz : same T z y)
    (X : Mask) : value k F B z T X = value k F B y T X := by
  by_cases h : value k F B y T X = 0
  · by_cases h' : value k F B z T X = 0
    · rw [h,h']
    have hy : same T y z := ⟨hz.1.symm,fun i j hv ↦ (hz.2 i j hv).symm⟩
    exact (restore k hs hy X h').symm
  exact restore k hs hz X h

theorem stable {F : offer} {B : Rule} (hs : Preserves k F B) : Split k F (piece k F B) := by
  refine ⟨decompose k _ _,fun y T s ↦ ?_⟩
  have hz : same T (y + part T s) y := by
    simpa only [compl_compl] using BlockRecords.agrees k Tᶜ y s
  funext X
  simp only [piece,congruent k hs hz]

theorem used {F : offer} {B : Rule} {y : Y} {T : Rows} (h : piece k F B y T ≠ 0) : T ∈ choices k F B y := by
  by_contra hn
  have he (X : Mask) : value k F B y T X = 0 := by
    unfold value
    split
    · rename_i hT
      by_contra hx
      exact hn (Finset.mem_image.mpr ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,hT⟩)
    · rfl
  apply h
  funext X
  simp [piece,he]

theorem count_used (F : offer) (B : Rule) (y : Y) :
    (active k (piece k F B) y).card ≤ (choices k F B y).card :=
  Finset.card_le_card fun T h ↦ used k (F := F) (B := B) (y := y) (T := T)
    (Finset.mem_filter.mp h).2

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskBlocks
