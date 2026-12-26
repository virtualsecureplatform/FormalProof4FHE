import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyPlantModel

/-! # Planting two row relations commutes with additive maps -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy

section

open LeftoverHash (binarySubsetSum tableEquivAt binaryCollisionCoordinate binaryRestDifference)
variable {D G H : Type} [Fintype D] [LinearOrder D] [AddCommGroup G] [AddCommGroup H]
theorem marked (A : D → G) (x y : D → Bool) (j : D) :
    forceAt j A x y j =
      let s := (∑ i ∈ Finset.univ.erase j, if x i then A i else 0) -
        ∑ i ∈ Finset.univ.erase j, if y i then A i else 0
      if x j then -s else s := by
  have h (t : D → Bool) :
      let e := tableEquivAt (G := G) j
      (∑ i ∈ Finset.univ.erase j, if t i then e.symm (0, (e A).2) i else 0) =
        ∑ i ∈ Finset.univ.erase j, if t i then A i else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [tableEquivAt, (Finset.mem_erase.mp hi).1]
  simp only [forceAt,tableEquivAt,Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,dite_eq_left rfl]
  simp only [binaryCollisionCoordinate,binaryRestDifference]
  have hx := h x
  have hy := h y
  simp only [tableEquivAt,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk] at hx hy ⊢
  rw [hx,hy]

theorem force_map (φ : G →+ H) (A : D → G) (x y : D → Bool) (i : D) :
    φ (force A x y i) = force (φ ∘ A) x y i := by
  by_cases h : x ≠ y
  · rw [force,force,dite_eq_left h,dite_eq_left h]
    by_cases hi : i = (differing h).val
    · subst i
      simp only [marked,apply_ite φ, map_neg,map_sub,map_sum,map_zero,Function.comp_apply]
    rw [force_away _ _ hi,force_away _ _ hi]
    rfl
  rw [force,force,dite_eq_right h,dite_eq_right h]
  rfl

theorem force_add (A B : D → G) (x y : D → Bool) (i : D) :
    force (A+B) x y i = force A x y i + force B x y i := by
  let T := fun j ↦ (A j,B j)
  let φ : G × G →+ G := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _
  exact (force_map φ T x y i).symm.trans
    (congrArg₂ (· + ·) (force_map (AddMonoidHom.fst _ _) T x y i)
      (force_map (AddMonoidHom.snd _ _) T x y i))

variable (k : ℕ) (π : Split k)

def reset (A : Fin (dimension k) → G) (x y : PairHalf k) (i : Fin (dimension k)) :=
  Sum.elim (force (fun j ↦ A (π (.inl j))) x.1 y.1)
    (force (fun j ↦ A (π (.inr j))) x.2 y.2) (π.symm i)

theorem reset_map (φ : G →+ H) (A : Fin (dimension k) → G) (x y : PairHalf k)
    (i : Fin (dimension k)) :
    φ (reset k π A x y i) = reset k π (φ ∘ A) x y i := by
  unfold reset
  cases π.symm i <;> exact force_map _ _ _ _ _

theorem reset_add (A B : Fin (dimension k) → G) (x y : PairHalf k) (i : Fin (dimension k)) :
    reset k π (A+B) x y i = reset k π A x y i + reset k π B x y i := by
  unfold reset
  cases π.symm i <;> exact force_add (fun j ↦ A _) (fun j ↦ B _) _ _ _

theorem reset_projection (C : Projection k) (x y : PairHalf k) (i : Fin (dimension k)) :
    plantedRows k π C x y i = reset k π C x y i := rfl

end

/-! ## The prescribed rows at the full GSW modulus -/

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "M" => count k

open LeftoverHash (binarySubsetSum)
variable (π : Split k)
abbrev Mask (j : ℕ) := Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (modulus j))
abbrev Body (j : ℕ) := Fin (count j) → ZMod (modulus j)

def plant (x y : PairHalf k) (A : Mask k) : Mask k := Matrix.of (reset k π A x y)

theorem plant_add (x y : PairHalf k) (A B : Mask k) :
    plant k π x y (A+B) = plant k π x y A + plant k π x y B := by
  ext i j
  exact congrFun (reset_add k π (fun i ↦ A i) (fun i ↦ B i) x y i) j

theorem plant_split (x y : PairHalf k) (A : Mask k) (a b : Half k) :
    binaryEmbed (assemble k π (a,b)) ᵥ* plant k π x y A =
      binarySubsetSum (force (fun i ↦ A (π (.inl i))) x.1 y.1) a +
      binarySubsetSum (force (fun i ↦ A (π (.inr i))) x.2 y.2) b := by
  funext i
  simp only [vecMul,dotProduct,Pi.add_apply,binarySubsetSum,Finset.sum_apply,ite_apply,Pi.zero_apply]
  rw [← π.sum_comp,Fintype.sum_sum_type]
  simp [binaryEmbed,assemble,ite_mul,plant,reset]

/-- All four inner products are exactly equal before the small mask error. -/
theorem plant_common (x y : PairHalf k) (A : Mask k) (a b : Half k)
    (ha : a = x.1 ∨ a = y.1) (hb : b = x.2 ∨ b = y.2) :
    binaryEmbed (assemble k π (a,b)) ᵥ* plant k π x y A =
      binaryEmbed (assemble k π x) ᵥ* plant k π x y A := by
  rw [plant_split,← Prod.eta x,plant_split]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [force_equal _ x.1 y.1,force_equal _ x.2 y.2]

def rowForm (x y : PairHalf k) (i : Fin N) : (Fin N → R) →+ R where
  toFun A := reset k π A x y i
  map_zero' := by
    have h := reset_add k π (0 : Fin N → R) 0 x y i
    rw [zero_add] at h
    exact (add_eq_left.mp h.symm)
  map_add' A B := reset_add k π A B _ _ _

def coefficients (x y : PairHalf k) (i t : Fin N) :=
  rowForm k π x y i (Pi.single t 1)

/-- A fixed dot product computes any requested coordinate. -/
theorem plant_dot (x y : PairHalf k) (A : Mask k) (i : Fin N) (j : Fin M) :
    plant k π x y A i j = (coefficients k π x y i ᵥ* A) j := by
  let L := rowForm k π x y i
  have he : plant k π x y A i j = L (fun t ↦ A t j) :=
    reset_map k π (Pi.evalAddMonoidHom _ j) (fun t ↦ A t) x y i
  have hs : (fun t ↦ A t j) = ∑ t, (A t j).val • (Pi.single t 1 : Fin N → R) := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp [Pi.single_apply,nsmul_eq_mul]
  rw [he,hs,map_sum]
  simp only [map_nsmul]
  simp only [nsmul_eq_mul,ZMod.natCast_zmod_val,vecMul,dotProduct]
  exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

end

/-! ## Separating the projected component from the encryption errors -/

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "M" => count k

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "T" => Mask k
local notation "Bdy" => Body k
abbrev Subsets (j : ℕ) := Recycle.Coins (count (atRoot j) + count (atRoot j)) (count j)
variable (hk : atRoot k ≤ k) (h : Subsets k) (H : Base k)

def rowMap : Image k →+ Bdy where
  toFun z := HelperEntropy.compressed (modulus_split k hk) h H z
  map_zero' := by
    funext j
    simp [HelperEntropy.compressed,Recycle.mix,binarySubsetSum]
  map_add' a b := by
    funext j
    simp only [HelperEntropy.compressed,add_vecMul,mix_add,Function.comp_apply,Pi.add_apply,map_add]

def clean (C : Projection k) : T :=
  Matrix.of fun i ↦ rowMap k hk h H (C i)

theorem clean_plant (C : Projection k) (x y : PairHalf k) :
    clean k hk h H (plantedRows k π C x y) = plant k π x y (clean k hk h H C) := by
  ext i j
  exact congrFun (reset_map k π (rowMap k hk h H) (fun a ↦ C a) x y i) j

theorem clean_body (C : Projection k) (s : Bits N) :
    binaryEmbed s ᵥ* clean k hk h H C =
      HelperEntropy.compressed (modulus_split k hk) h H (binaryEmbed s ᵥ* C) := by
  let φ := rowMap k hk h H
  change _ = φ (binaryEmbed s ᵥ* C)
  have he {v a : ℕ} (B : Matrix (Fin N) (Fin a) (ZMod v)) :
      binaryEmbed s ᵥ* B = ∑ i, if s i then B i else 0 := by
    funext j
    simp only [vecMul,dotProduct,binaryEmbed,Finset.sum_apply,ite_apply,Pi.zero_apply]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp
  simp only [he,map_sum,apply_ite φ,map_zero]
  rfl

abbrev Low (j : ℕ) := Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (padding j))
abbrev Err (j : ℕ) := Matrix (Fin (dimension j)) (Fin (count (atRoot j)+count (atRoot j)))
  (ZMod (modulus (atRoot j)))

variable (c : Low k) (E : Err k)

def smallPart := expand (modulus k) c h E

theorem expand_apply {n q u v r l : ℕ} [NeZero u] [NeZero v]
    (hq : q = u*v) (a : Matrix (Fin n) (Fin l) (ZMod u))
    (g : Recycle.Coins r l) (B : Matrix (Fin n) (Fin r) (ZMod v)) (i : Fin n) (j : Fin l) :
    expand q a g B i j = ((a i j).val : ZMod q) +
      HelperEntropy.high hq (Recycle.mix (B i) g j) := by
  change ((a i j).val : ZMod q) + ↑(u * ((∑ t, if g j t then (fun i ↦ B i t) else 0) i).val) = _
  simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,HelperEntropy.high,Recycle.mix,binarySubsetSum,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem smallPart_apply (i : Fin N) (j : Fin M) :
    smallPart k h c E i j = ((c i j).val : R) +
      HelperEntropy.high (modulus_split k hk) (Recycle.mix (E i) h j) :=
  expand_apply _ _ _ _ _ _

theorem expand_split (C : Projection k) :
    expand (modulus k) c h (C * H + E) = clean k hk h H C + smallPart k h c E := by
  ext i j
  change smallPart k h c (C * H + E) i j = clean k hk h H C i j + smallPart k h c E i j
  rw [smallPart_apply k hk,smallPart_apply k hk]
  let φ := HelperEntropy.high (modulus_split k hk)
  change ((c i j).val : R) + φ (Recycle.mix (C i ᵥ* H + E i) h j) =
    φ (Recycle.mix (C i ᵥ* H) h j) + (((c i j).val : R) + φ (Recycle.mix (E i) h j))
  rw [mix_add,Pi.add_apply,map_add,add_left_comm]

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
