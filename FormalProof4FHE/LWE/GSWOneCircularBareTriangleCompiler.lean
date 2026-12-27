import FormalProof4FHE.LWE.GSWOneCircularBlockChoiceTransfer
import FormalProof4FHE.LWE.GSWOneCircularNativeTriangleCircuit

/-! # Same public table compiler for quadratic and ordinary equations -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BareTriangle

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

/-! ## The product compiler on ordinary linear inputs -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "K" => Core.compiler e a g pub
local notation "mag" => LatticeCrypto.centeredRepr

open Core (pad cut builder)
open Product (value amplify)
local notation "AType" => Recycle.Table (Recycle.Vec q d) (d.choose 2)
local notation "FType" => Recycle.Vec q (d.choose 2)

theorem zero_le (t : ℕ) : (mag (0 : ZMod q)).natAbs ≤ t := by
  simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le t)

theorem lookup (s : Bits d) (A : AType) (f : FType) {t : ℕ}
    (hf : ∀ i, (mag (f i)).natAbs ≤ t) (i j : Fin n) (hij : i ≠ j) :
    (mag (value (binaryEmbed (pad e s))
      (builder e (encode (binaryEmbed s) A f) 0 i j))).natAbs ≤ t := by
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  cases u <;> cases v
  case inl.inl u v =>
    have huv : u ≠ v := by intro h; subst v; exact hij rfl
    simp only [Core.builder,Equiv.symm_apply_apply,Core.raised]
    have hh : value (binaryEmbed s) (Triangle.read (encode (binaryEmbed s) A f) u v) =
        f (Triangle.slot u v huv) := by
      simp only [Triangle.read,dite_eq_left huv,encode,Recycle.batch,value,Pi.add_apply,
        vecMul,dotProduct,mul_neg,Finset.sum_neg_distrib]
      abel
    rw [hh]
    exact hf _
  all_goals simpa [Core.builder,value] using zero_le (q := q) t

theorem amplify_le (s : Bits n) (c t : ℕ) (ht : 2^(c-a)*t ≤ 2^a) (z : Product.Term q n)
    (hz : (mag (value (binaryEmbed s) z)).natAbs ≤ t) :
    (mag (value (binaryEmbed s) (amplify a c z))).natAbs ≤ 2^a := by
  rw [amplify]
  split
  · simpa [value] using zero_le (q := q) (2^a)
  simp only [value,dotProduct_smul,smul_eq_mul,← mul_add]
  refine (centeredRepr_mul_natAbs_le _ _).trans ((Nat.mul_le_mul ?_ hz).trans ht)
  simpa using centeredRepr_natCast_natAbs_le (q := q) (2^(c-a))

theorem term_bound (s : Bits d) (A : AType) (f : FType) {t : ℕ}
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * t ≤ 2 ^ a)
    (hf : ∀ i, (mag (f i)).natAbs ≤ t) (c : Fin M) :
    (mag (value (binaryEmbed (pad e s))
      (Core.term e (encode (binaryEmbed s) A f) a g pub c))).natAbs ≤ 2^a := by
  unfold Core.term Product.term
  unfold errorCount at c
  refine Fin.addCases (fun _ ↦ ?_) (fun i ↦ ?_) c
  · simpa [value] using zero_le (q := q) (2^a)
  simp only [Fin.addCases_right,Product.control]
  cases h : (fullLayout g n).coordinate i with
  | none => simpa [value] using zero_le (q := q) (2^a)
  | some j =>
    by_cases hj : j = encryptedIndex g i
    · simpa [hj,value] using zero_le (q := q) (2^a)
    simp only [ite_eq_right hj]
    exact amplify_le a _ _ _ (hs _) _ (lookup e s A f hf _ _ (Ne.symm hj))

theorem ordinary_bound (s : Bits d) (A : AType) (f : FType) {t : ℕ}
    (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * t ≤ 2 ^ a)
    (hf : ∀ i, (mag (f i)).natAbs ≤ t) :
    ¬Reduction.bad K 0 (2^a) (s,encode (binaryEmbed s) A f,0) := by
  rintro ⟨i,hi⟩
  have hc := term_bound e g pub a s A f hs hf i
  apply hi.not_ge
  simp only [Core.pad_eq,value] at hc
  rw [← Core.dot_cut] at hc
  simpa only [Reduction.residual,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,zero_add,
    Core.compiler,vecMul,cut,sub_zero] using! hc

end

/-! ## A single table test for the real and ordinary branches -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (d.choose 2)
local notation "Body" => Fin (d.choose 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "K" => Core.compiler e a g pub
local notation "G" => Restriction.internal e g pub
local notation "W" => UniformInterval.sample q
local notation "mag" => LatticeCrypto.centeredRepr

open NativeTriangle (test low_small raise_real)

theorem point_zero (hp : p = v*h) (hq : q = u*v) (hl : q = l*p)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (F : Funs) (s : Bits d) (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ B) :
    |(𝔼 A : Mask, Pr[= true | test u v (W R t) (correction e g pub a l) F
      (encode (binaryEmbed s) A f)].toReal) -
      score (Reduction.draw 0 R t s 0) F| ≤ realCost v u d M R t B a := by
  refine (abs_sub_le _ _ _).trans (add_le_add
    (NativeTriangle.real hp hq R t (correction e g pub a l) F s _ B
      (fun i ↦ (low_small hp _).trans (hf i))) ?_)
  rw [← Finset.expect_const (ι := Mask) Finset.univ_nonempty (score (Reduction.draw 0 R t s 0) F)]
  refine uniform_average _ _ fun A ↦ ?_
  unfold NativeTriangle.correction
  rw [raise_real hl]
  refine compiled_bound K 0 R t F s _ (2^a) ?_
  exact ordinary_bound e g pub a _ _ _ hs (fun i ↦
    (HelperEntropy.high_bound hl _).trans (Nat.mul_le_mul_left _ (hf i)))

def sample (b : ℕ) (χ : ProbComp P) (s : Bits d) (flag : Bool) : ProbComp Tri := do
  let f ← ProbComp.sampleIID (d.choose 2) χ
  let A ← $ᵗ Mask
  return encode (binaryEmbed s) A (f + if flag then Triangle.signal b s else 0)

def output (R t : ℕ) (s : Bits d) (flag : Bool) : ProbComp Batch :=
  Reduction.draw (if flag then G else 0) R t s 0

theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p) {b : ℕ}
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (R t B : ℕ) (hs : ∀ j : Fin g.levels, 2 ^ (j.val - a) * (l*B) ≤ 2^a)
    (χ : ProbComp P) (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ B)
    (F : Funs) (s : Bits d) (flag : Bool) :
    |score (sample b χ s flag) (test u v (W R t) (correction e g pub a l) F) -
      score (output e g pub R t s flag) F| ≤ realCost v u d M R t B a := by
  simp only [score,sample,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← expectation_const (ProbComp.sampleIID N χ)
    (expectation (output e g pub R t s flag) fun x ↦ Pr[= true | F x].toReal)]
  refine iid_average _ _ _ fun f h ↦ ?_
  have he (i : Fin N) := hf _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i)
  cases flag
  · simpa only [Bool.false_eq_true,ite_false,add_zero,output,score,PartialSearch.event] using
      point_zero e g pub a hp hq hl R t B hs F s f he
  · simpa only [ite_true,output,score,PartialSearch.event] using
      NativeTriangle.point e g pub a hp hq hl ha hb hg R t B hs F s f he

end

end FormalProof4FHE.LWE.GSWOneCircular.BareTriangle
