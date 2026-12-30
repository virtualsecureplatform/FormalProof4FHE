import FormalProof4FHE.LWE.GSWOneCircularRecycleVarianceChoice

/-! # One score bound for all readers at a fixed seed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedEnvelope
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (encode pack rows)
open NativeResize (liftTest loadBatch ready)
open NativeTriangle (low place move test down_merge split_table split_masks down)
open TriangleCenter (yes)
open RecycleVariance (error)
open NativeBias (uniform_average)

/-! ## A common ideal error controlled only by the low input table -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "Source" => BatchTranscript (ZMod p) n r
local notation "Base" => BatchTranscript (ZMod v) n r
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "col" => Recycle.Col v n
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m

noncomputable def joint (v m : ℕ) [NeZero v] (X : Source) :=
  error m (pack.symm (down v X))

theorem seed (hq : q = u*v) (χ : ProbComp Q) (F : Reader) (L : Base) (z : Raw) :
    |yes (liftTest u χ (move F z) L) - score ($ᵗ Raw) F| ≤ error m (pack.symm L) := by
  let K := fun Y : Recycle.Table col m ↦ loadBatch u χ (move F z) (pack Y)
  have hi : (𝔼 Y, yes (K Y)) = score ($ᵗ Raw) F := by
    rw [← NativeTriangle.move_uniform F z,← NativeResize.lift_fair hq χ]
    exact Fintype.expect_equiv pack _ _ fun _ ↦ rfl
  have hh := RecycleVariance.apply (pack.symm L) K
  rw [hi] at hh
  simpa only [K,Recycle.pack_mix,Equiv.apply_symm_apply,yes,liftTest,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] using hh

omit [NeZero p] in
theorem fair (hq : q = u*v) (χ : ProbComp Q) (Z : Shift) (F : Reader) (X : Source) :
    |yes (test u v χ Z F X) - score ($ᵗ Raw) F| ≤ joint v m X :=
  seed hq χ F _ _

theorem joint_mass (hp : p = v*h) :
    4 * (𝔼 X : Source, (joint v m X)^2) ≤
      (m:ℝ)^2 * (Fintype.card col / (2:ℝ)^r) := by
  rw [split_table hp]
  simp only [joint,down_merge hp,Finset.expect_const Finset.univ_nonempty]
  rw [← Fintype.expect_equiv pack (fun A ↦ (error m A)^2) _ (fun A ↦ by
    rw [Equiv.symm_apply_apply])]
  exact RecycleVariance.estimate r m

end

/-! ## The low mask controls every secret and bounded error tape -/

section

variable {q u v p h n m r : ℕ} [NeZero q] [NeZero u] [NeZero v] [NeZero p] [NeZero h]
local notation "V" => ZMod v
local notation "Vec" => Recycle.Vec v n
local notation "SmallMask" => Recycle.Table (Recycle.Vec v n) r
local notation "InputMask" => Recycle.Table (Recycle.Vec p n) r
local notation "InputBody" => Fin r → ZMod p
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Reader" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Shift" => BatchTranscript (ZMod p) n r → BatchTranscript (ZMod q) n m
local notation "mag" => LatticeCrypto.centeredRepr
local notation "W" => UniformInterval.sample q

def sift (v : ℕ) (A : InputMask) : Recycle.Table (Recycle.Vec v n) r :=
  fun j i ↦ ((A j i).val : ZMod v)

noncomputable def masks (v m : ℕ) [NeZero v] (A : InputMask) := error m (sift v A)

omit [NeZero v] [NeZero h] in
theorem restrict (hp : p = v*h) (s : Bits n) (A : InputMask) (f : InputBody) :
    down v (encode (binaryEmbed s) A f) =
      encode (binaryEmbed s) (sift v A) (low hp ∘ f) := by
  apply Prod.ext
  · ext i j
    rfl
  have he (i j) : low hp (rows A i j) = rows (sift v A) i j := NativeTriangle.low_apply hp _
  funext j
  simp only [down,encode,Recycle.batch,Pi.add_apply,← NativeTriangle.low_apply hp,
    map_add,vecMul,dotProduct,map_sum,map_mul,he,Function.comp_apply]
  simp [binaryEmbed]

theorem masks_mass (hp : p = v*h) :
    4 * (𝔼 A : InputMask, (masks v m A)^2) ≤
      (m:ℝ)^2 * (Fintype.card Vec / (2:ℝ)^r) := by
  have he (L : SmallMask) (U : Recycle.Table (Recycle.Vec h n) r) :
      sift v (place p L U) = L := by
    funext j i
    exact (NativeTriangle.low_apply hp _).symm.trans
      (NativeTriangle.low_join hp (L j i) (U j i))
  rw [split_masks hp]
  simp only [masks,he,Finset.expect_const Finset.univ_nonempty]
  exact RecycleVariance.estimate r m

theorem fixed (hq : q = u*v) (R t : ℕ) (F : Reader)
    (z : Raw) (s : Bits n) (A : SmallMask) (f : Fin r → V)
    (B : ℕ) (hf : ∀ j, (mag (f j)).natAbs ≤ B) :
    |yes (liftTest u (W R t) (move F z) (encode (binaryEmbed s) A f)) -
      score (Tangent.Twin.fixed (W R t) m s) (move F z)| ≤
      Reduction.loss m R t (NativeResize.movement n r u B) + error m A := by
  have he := RecycleVariance.apply A (ready (v := v) u (W R t) (move F z) s)
  simp only [yes,NativeResize.lifted_mask hq] at he
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ he)
  rw [yes,liftTest]
  simp only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact uniform_average _ _ (NativeResize.compare_at hq R t (move F z) s A f B hf)

omit [NeZero h] in
theorem real (hp : p = v*h) (hq : q = u*v) (R t : ℕ) (Z : Shift) (F : Reader)
    (s : Bits n) (A : InputMask) (f : InputBody) (B : ℕ)
    (hf : ∀ j, (mag (low hp (f j))).natAbs ≤ B) :
    |yes (test u v (W R t) Z F (encode (binaryEmbed s) A f)) -
      score (Tangent.Twin.fixed (W R t) m s) (move F (Z (encode (binaryEmbed s) A f)))| ≤
      Reduction.loss m R t (NativeResize.movement n r u B) + masks v m A := by
  rw [test,restrict hp]
  exact fixed hq R t _ _ _ _ _ _ hf

end

end FormalProof4FHE.LWE.GSWOneCircular.SeedEnvelope
