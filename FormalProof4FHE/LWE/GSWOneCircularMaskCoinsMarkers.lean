import FormalProof4FHE.LWE.GSWOneCircularMaskCoinsPrice

/-! # Taking the hidden bits from the actual mask -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open ControlSlots (Single slopes affine)

/-! ## Replacing marker bits without conditioning the LWE masks -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "R" => ZMod (modulus k)
local notation "Entry" => Fin (dimension k)
local notation "Pos" => Fin (count k)
local notation "Coins" => Bits l

open NativePublic (rowMask row_phase)
local notation "Marks" => Fin l ↪ Fin (count k)

theorem even : 2 ∣ modulus k := by
  unfold modulus scale
  exact dvd_pow_self _ (by positivity)

def low (x : R) : Bool := decide (ZMod.castHom (even k) (ZMod 2) x = 1)

theorem low_val (x : R) :
    ZMod.castHom (even k) (ZMod 2) x = if low k x then 1 else 0 := by
  have h : ∀ a : ZMod 2, a = if decide (a = 1) then 1 else 0 := by decide
  exact h _

theorem low_put (x : R) (t : Bool) :
    low k (x - (if low k x then 1 else 0) + (if t then 1 else 0)) = t := by
  rw [low,map_add,map_sub,low_val k x]
  cases low k x <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte,map_one,map_zero] <;>
    decide

noncomputable def read (p : Entry) (J : Marks) (A : Mask) : Coins :=
  fun i ↦ low k (A p (J i))

noncomputable def bits (J : Marks) (r : Coins) : Body :=
  binaryEmbed (assign J (fun _ ↦ false) r)

noncomputable def tag (p : Entry) (J : Marks) (r : Coins) : Mask :=
  rowMask p (bits k J r)

theorem tag_entry (p : Entry) (J : Marks) (r : Coins) (i : Fin l) :
    tag k p J r p (J i) = if r i then 1 else 0 := by
  simp [tag,rowMask,bits,binaryEmbed,assign_at]

theorem tag_out (p : Entry) (J : Marks) (r : Coins) (a : Entry) (j : Pos)
    (h : a ≠ p ∨ j ∉ Set.range J) : tag k p J r a j = 0 := by
  rcases h with h|h
  · simp [tag,rowMask,h]
  simp [tag,rowMask,bits,binaryEmbed,assign_out _ _ _ _ h]

theorem stamp_row (p : Entry) (L : Pool) (r : Coins) (hp : p ∉ Set.range L) (j : Pos) :
    stamp k L r p j = 0 := by
  apply NativeOracle.columns k _ _ _ j
  · exact fun i ↦ stamp_public k L r i p
  rintro ⟨i,v⟩ d
  cases v using Fin.cases
  · exact stamp_body k L r i p d
  next t =>
    by_cases h : p = t
    · subst t
      simp [stamp_pair,hp]
    simp [stamp_pair,h]

noncomputable def replace (p : Entry) (J : Marks) (A : Mask) (r : Coins) : Mask :=
  A - tag k p J (read k p J A) + tag k p J r

theorem read_replace (p : Entry) (J : Marks) (A : Mask) (r : Coins) :
    read k p J (replace k p J A r) = r := by
  funext i
  simp only [read,replace,Matrix.add_apply,Matrix.sub_apply,tag_entry]
  exact low_put k _ _

theorem read_add (L : Pool) (p : Entry) (hp : p ∉ Set.range L)
    (J : Marks) (A : Mask) (r : Coins) :
    read k p J (A + stamp k L r) = read k p J A := by
  funext i
  simp only [read,Matrix.add_apply,stamp_row k p L r hp,add_zero]

theorem read_sub (L : Pool) (p : Entry) (hp : p ∉ Set.range L)
    (J : Marks) (A : Mask) (r : Coins) :
    read k p J (A - stamp k L r) = read k p J A := by
  funext i
  simp only [read,Matrix.sub_apply,stamp_row k p L r hp,sub_zero]

end

/-! ## An exact uniform coupling for the marker and the normalized masks -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "Obs" => HelperEntropy.Observation k
local notation "Body" => Affine.Body k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Mask" => PlantedMasks.Mask k
local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

open NativePublic (rowMask row_phase)
local notation "Marks" => Fin l ↪ Fin (count k)

noncomputable def draw (L : Pool) (p : Entry) (J : Marks) (A : Mask) (r : Coins) : Mask :=
  replace k p J A r - stamp k L r

theorem read_draw (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (A : Mask) (r : Coins) : read k p J (draw k L p J A r) = r := by
  rw [draw,read_sub k L p hp,read_replace]

noncomputable def shuffle (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) :
    (Mask × Coins) ≃ (Mask × Coins) where
  toFun X := (draw k L p J X.1 X.2,read k p J X.1)
  invFun X := (replace k p J X.1 X.2 + stamp k L (read k p J X.1),read k p J X.1)
  left_inv := by
    rintro ⟨A,r⟩
    simp only [replace,read_draw k L p hp,Prod.mk.injEq,and_true]
    unfold draw replace
    abel
  right_inv := by
    rintro ⟨A,r⟩
    simp only [draw,read_add k L p hp,read_replace,Prod.mk.injEq,and_true]
    rw [replace,read_add k L p hp,read_replace]
    unfold replace
    abel

theorem expectation_draw (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (F : Mask → ℝ) :
    (𝔼 r, 𝔼 A, F (draw k L p J A r)) = 𝔼 A, F A := by
  have he := Fintype.expect_equiv (shuffle k L p hp J)
    (fun X ↦ F (draw k L p J X.1 X.2)) (fun X ↦ F X.1) (fun _ ↦ rfl)
  rw [WordSwap.mean_prod,WordSwap.mean_prod] at he
  rw [Finset.expect_comm]
  simpa only [Finset.expect_const Finset.univ_nonempty] using he

/-- Within the released key the bottom bit of every marker is
zero. Each selected owner contributes one common shift at the
other selected targets. -/
noncomputable def release (L : Pool) (p : Entry) (J : Marks) (X : Obs) : Obs :=
  let r := read k p J X.1
  (X.1 + stamp k L r - tag k p J r,X.2)

noncomputable def restore (L : Pool) (p : Entry) (J : Marks) (X : Obs) (r : Coins) : Obs :=
  (X.1 - stamp k L r + tag k p J r,X.2)

theorem complete (L : Pool) (p : Entry) (J : Marks) (X : Obs) :
    restore k L p J (release k L p J X) (read k p J X.1) = X := by
  refine Prod.ext ?_ rfl
  simp only [restore,release]
  abel

theorem release_draw (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (A : Mask) (r : Coins) (z : Body) :
    release k L p J (draw k L p J A r,z) = (A - tag k p J (read k p J A),z) := by
  refine Prod.ext ?_ rfl
  simp only [release,read_draw k L p hp]
  unfold draw replace
  abel

theorem recover (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (X : Obs) (r : Coins) :
    let Y := restore k L p J (release k L p J X) r
    release k L p J Y = release k L p J X ∧ read k p J Y.1 = r := by
  let A := X.1 + stamp k L (read k p J X.1)
  have ha : read k p J A = read k p J X.1 := read_add k L p hp _ _ _
  have he : restore k L p J (release k L p J X) r = (draw k L p J A r,X.2) := by
    refine Prod.ext ?_ rfl
    simp only [restore,release,draw,replace,ha]
    unfold A
    abel
  dsimp only
  rw [he,release_draw k L p hp,ha]
  exact ⟨rfl,read_draw k L p hp J A r⟩

theorem zeroed (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks) (X : Obs) :
    read k p J (release k L p J X).1 = fun _ ↦ false := by
  have he : tag k p J (fun _ ↦ false) = 0 := by
    ext i j
    by_cases hj : j ∈ Set.range J
    · obtain ⟨t,rfl⟩ := hj
      simp [tag,rowMask,bits,binaryEmbed,assign_at]
    exact tag_out k p J _ i j (.inr hj)
  let A := X.1 + stamp k L (read k p J X.1)
  have ha : read k p J A = read k p J X.1 := read_add k L p hp _ _ _
  have hh := read_replace k p J A (fun _ ↦ false)
  rw [replace,ha,he,add_zero] at hh
  exact hh

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCoins
