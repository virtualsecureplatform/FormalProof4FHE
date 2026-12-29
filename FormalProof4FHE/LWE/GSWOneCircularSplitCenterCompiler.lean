import FormalProof4FHE.LWE.GSWOneCircularMaskSupportsSecurity

/-! # Different error tolerances for the high and low parts of the same table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitCenter
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open scoped Topology

open FormalProof4FHE.BlockBinary

/-! ## Separate the allowed output error from the low gadget levels -/

section

open GSWGadget Reduction Product

variable {q n r : ℕ} [NeZero q] (params : Parameters q) (p a : ℕ)
  (H : Builder q n r)

theorem amplify_bound (T d U : ℕ) (hu : 2^a ≤ U) (hscale : 2 ^ (d - a) * T ≤ U)
    (bits : Fin n → Bool) (i j : Fin n) (h : Term q n)
    (hh : (LatticeCrypto.centeredRepr (Product.value (GSWSelfKey.binaryEmbed bits) h +
      2 ^ a * GSWSelfKey.binaryEmbed bits i * GSWSelfKey.binaryEmbed bits j)).natAbs ≤ T) :
    (LatticeCrypto.centeredRepr (Product.value (GSWSelfKey.binaryEmbed bits) (Product.amplify a d h) +
      2 ^ d * GSWSelfKey.binaryEmbed bits i * GSWSelfKey.binaryEmbed bits j)).natAbs ≤ U := by
  unfold Product.amplify
  split
  next hd =>
    have h0 := centeredRepr_natCast_natAbs_le (q := q) 0
    have h1 := (centeredRepr_natCast_natAbs_le (q := q) (2 ^ d)).trans
      ((Nat.pow_le_pow_right (by decide) hd.le).trans hu)
    cases hi : bits i <;> cases hj : bits j <;>
      simp [Product.value, GSWSelfKey.binaryEmbed, hi, hj] at h0 h1 ⊢ <;> omega
  next hd =>
    have hmul := centeredRepr_mul_natAbs_le ((2 : ZMod q) ^ (d - a))
      (Product.value (GSWSelfKey.binaryEmbed bits) h +
        2 ^ a * GSWSelfKey.binaryEmbed bits i * GSWSelfKey.binaryEmbed bits j)
    have hpow : (LatticeCrypto.centeredRepr ((2 : ZMod q) ^ (d - a))).natAbs ≤ 2 ^ (d - a) := by
      simpa using centeredRepr_natCast_natAbs_le (q := q) (2 ^ (d - a))
    refine le_trans (le_of_eq ?_) (hmul.trans ((Nat.mul_le_mul hpow hh).trans hscale))
    congr 2
    have he : (2 : ZMod q) ^ d = 2 ^ (d - a) * 2 ^ a := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    simp only [Product.value, dotProduct_smul, smul_eq_mul, he]
    ring

theorem column_bound (T U : ℕ) (hu : 2^a ≤ U) (hb : params.base = 2)
    (hs : ∀ d : Fin params.levels, 2 ^ (d.val - a) * T ≤ U)
    (t : Tape q n r (errorCount params n p)) (ht : ¬miss params p a H T t)
    (c : Fin (errorCount params n p)) :
    (LatticeCrypto.centeredRepr (Product.value (GSWSelfKey.binaryEmbed t.1) (term params p a H t.2.1 c) -
      Layout.cross params n p (GSWSelfKey.binaryEmbed t.1) c)).natAbs ≤ U := by
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ U := by
    exact (by simpa using centeredRepr_natCast_natAbs_le (q := q) 0 :
      (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ 0).trans (Nat.zero_le _)
  unfold term Layout.cross errorCount
  refine Fin.addCases (fun _ ↦ ?_) (fun k ↦ ?_) c
  · simpa [Product.value] using hz
  simp only [Fin.addCases_right, Product.control]
  unfold quadratic
  cases hc : (fullLayout params n).coordinate k with
  | none => simpa [Product.value, mulVec, dotProduct] using hz
  | some j =>
    by_cases hj : j = encryptedIndex params k
    · simpa [hj, Product.value, mulVec, dotProduct] using hz
    have he := amplify_bound a T _ U hu (hs (GSWSelfKey.selfKeyPosition n params.levels k).2.2)
      t.1 (encryptedIndex params k) j (H t.2.1 (encryptedIndex params k) j)
      (Nat.le_of_not_gt fun h ↦ ht ⟨_, _, Ne.symm hj, h⟩)
    refine le_trans (le_of_eq ?_) he
    congr 2
    simp [hj, mulVec, dotProduct, mul_ite, fullLayout, GSWSelfKey.selfKeyLayout,
      TFHE.Gadget.Base.gadget, hb]
    ring

end

section

open Recycle Reduction Restriction GSWTranscriptCompiler Core

variable {q n d l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (s : Fin d → Bool) (a : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
variable (f : Vec q (d.choose 2)) (A : Recycle.Table (Vec q d) (d.choose 2))
local notation "Y" => encode (binaryEmbed s) A (f + Triangle.signal (q := q) a s)

theorem compile_bound (T U : ℕ) (hu : 2^a ≤ U) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * T ≤ U)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ T) :
    ¬bad (compiler e a g p) (internal e g p) U (s, Y, 0) := by
  rintro ⟨i, hi⟩
  have hc := column_bound g p a (builder e Y) T U hu hb hs (pad e s, 0, 0)
    (no_miss e s a g p f A T hf) i
  apply hi.not_ge
  simp only [pad_eq, Product.value] at hc
  rw [← dot_cut] at hc
  simpa only [Reduction.residual, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zero_add,
    compiler, term, vecMul, Core.cut, internal] using! hc

end

/-! ## Separate error budgets before and after reduction to the low bits -/

section

open Recycle (rows encode)
open NativeTriangle (low test)
variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

open NativeTriangle (realCost correction compiled_bound raise_source low_signal)
theorem split_bound (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B D y : ℕ) (ha' : 2^a ≤ 2^y)
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*D) ≤ 2^y)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ D)
    (hlo : ∀ i, (mag (low hp (f i))).natAbs ≤ B) :
    (𝔼 A : Mask, |yes (test u v (W R t) (correction e g pub a l) F
      (encode (binaryEmbed s) A (f + Triangle.signal b s))) -
      score (Reduction.draw G R t s 0) F|) ≤ realCost v u d M R t B y := by
  have he (i : Triangle.Index d) :
      (mag (low hp ((f + Triangle.signal (q := p) b s) i))).natAbs ≤ B := by
    rw [Pi.add_apply,map_add,low_signal hp s hb,add_zero]
    exact hlo i
  have hx := TriangleCenter.real hp hq R t (correction e g pub a l) F s _ B he
  refine le_trans ?_ (add_le_add hx (le_refl (Reduction.loss M R t (2^y))))
  conv_rhs =>
    rhs
    rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty (Reduction.loss M R t (2^y))]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  unfold NativeTriangle.correction
  rw [raise_source hl s ha]
  refine compiled_bound K G R t F s _ (2^y) ?_
  apply compile_bound _ _ _ _ _ _ _ _ _ ha' hg hs
  exact fun i ↦ (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitCenter
