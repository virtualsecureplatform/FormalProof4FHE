import FormalProof4FHE.LWE.GSWOneCircularBlockChancePairs

/-! # Pair supports for the fresh GSW comparison -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockChance
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)
open IntervalBits (band)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open PrecisionGates (twoWidths)
open FreshBlockMean (shift profile)

/-! ## Pair supports of terms with the fresh noise law -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "Rel" => Finset (Pos × Pos)

def Supported (V : Rel) (F : Y → ℝ) :=
  ∀ T : SetK, (∀ p ∈ V, ¬Meets T p) → ∀ v u, F (v + shift k T u) = F v

def Budget (r : ℕ) (B : ℝ) (F : Y → ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (V : J → Rel) (f : J → Y → ℝ),
    (∀ i, (V i).card ≤ r ∧ Supported k (V i) (f i)) ∧
    (∀ v, (∑ i, |f i v|) ≤ B) ∧ F = ∑ i, f i

def Near (r : ℕ) (B δ : ℝ) (F : Y → ℝ) :=
  ∃ G, Budget k r B G ∧ ∀ v, |F v - G v| ≤ δ

theorem large : 2 ≤ N := by
  rw [size_eq]
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem rare {r : ℕ} {B : ℝ} {G : Y → ℝ} (hg : Budget k r B G)
    (H : SetK) (hr : Room N H.card r (band k)) :
    RareShift.Budget (FreshBlockMean.move k (block H)) (band k) B G := by
  obtain ⟨J,hJ,V,f,h,hb,he⟩ := hg
  refine ⟨J,hJ,fun i ↦ touched H (V i) Table,f,?_,hb,he⟩
  intro i
  refine ⟨small _ _ _ (large k) (h i).1 hr,?_⟩
  intro u hu v
  exact (h i).2 _ (fun p hp hm ↦ hu ⟨p,hp,hm⟩) v u.2

theorem close {r m : ℕ} {B δ : ℝ} {F : Y → ℝ} (hf : Near k r B δ F)
    (hm : m ≤ N) (hr : Room N m r (band k)) :
    FreshBlockMean.Close k m B δ F := by
  obtain ⟨G,hg,he⟩ := hf
  obtain ⟨H,_,hh⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : SetK).card by simpa using hm)
  refine ⟨_,inferInstance,inferInstance,block H,fun π ↦ (card H π).trans hh |>.ge,G,?_,he⟩
  rw [← hh] at hr
  exact rare k hg H hr

end

/-! ## Counting at both binary-secret LWE dimensions -/

section

def Range (d r : ℕ → ℕ) :=
  ∀ᶠ k in atTop, Room (dimension k) (d (atRoot k)) (r k) (band k)

theorem fits {d : ℕ → ℕ} (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ k in atTop, d (atRoot k) ≤ dimension k := by
  filter_upwards [smaller] with i hi
  refine (hd _).trans ?_
  rw [size_eq,size_eq]
  gcongr

theorem widths {r : ℕ → ℕ}
    (hr : ∀ᶠ k in atTop, 324*band k*r k ≤ (k+1)^8) : Range twoWidths r := by
  filter_upwards [hr,eventually_ge_atTop 9] with k hk h
  apply enough (large k)
  rw [size_eq,twoWidths]
  calc
    _ ≤ 4*band k*r k * (2*(9*(k+1)))^2 := by
      have h' := PrecisionGates.at_root k h
      gcongr
    _ = 4*(324*band k*r k)*(k+1)^2 := by ring
    _ ≤ 4*(k+1)^8*(k+1)^2 := by gcongr
    _ = _ := by ring

theorem native_size {r : ℕ → ℕ}
    (hr : ∀ᶠ k in atTop, 4*9^5*band k*r k ≤ (k+1)^5) : Range dimension r := by
  filter_upwards [hr,eventually_ge_atTop 9] with k hk h
  apply enough (large k)
  rw [size_eq,size_eq]
  calc
    _ = 4*band k*r k * (4*((atRoot k+1)^2)^5) := by ring
    _ ≤ 4*band k*r k * (4*(9*(k+1))^5) := by
      have h' := PrecisionGates.at_root k h
      gcongr
    _ = 4*(4*9^5*band k*r k)*(k+1)^5 := by ring
    _ ≤ 4*(k+1)^5*(k+1)^5 := by gcongr
    _ = _ := by ring

def limit (k : ℕ) := (k+1)^8 / (324*band k)

theorem limit_range : Range twoWidths limit :=
  widths <| Eventually.of_forall fun _ ↦ Nat.mul_div_le _ _

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Fits (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (r : ℕ → ℕ) (B : Polynomial ℕ) (δ : ℕ → ℝ), Range d r ∧
    negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, Near i (r i) ↑(B.eval i) (δ i) (profile i (D i))

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (hf : Fits d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨r,B,δ,hr,he,hf⟩ := hf
  refine FreshBlockMean.security d hd hl P D hD ⟨B,δ,he,?_⟩
  filter_upwards [fits hd,hr,hf] with i hm ht h
  exact close i h hm ht

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockChance
