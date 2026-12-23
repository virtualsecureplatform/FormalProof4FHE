import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverRelation
import FormalProof4FHE.LWE.GSWOneCircularWeightedGates

/-! # The public coefficient route cannot meet its rate under binary LWE -/

open Matrix OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Barrier
open Tangent GSWSelfKey GSWQuadraticPreimage
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Security (first second distinct count)
open Tensor (widthPoly width_eval)
open Tensor.Frame.Systematic (dimPoly dim_eval)

section Gates
variable {q n r w b : ℕ} [NeZero q] (u v : Fin n)
local notation "Raw" => BatchTranscript (ZMod q) n r

def fee (n r w : ℕ) := (n+1)*r*w*(adder w)

omit [NeZero q] in
theorem gates (hq : q = 2^w) (g : Matrix (Fin n) (Fin r) (ZMod q) → Bool)
    (hg : Builds (batch q n r w) {fun X ↦ g X.1} b) :
    Builds (batch q n r w) {test u v g} (fee n r w + b) := by
  let f := fun X : Raw ↦ (insertBody u v X,X.2)
  have hi := input (q := q) (n := n) (m := r) (w := w)
  have hf : BatchSize (batch q n r w) w f (adder w) := by
    constructor
    · intro i j
      by_cases h : i = u
      · simp only [f,insertBody,Matrix.of_apply,h,ite_true]
        simpa only [zero_add] using plus hq (hi.body j) (hi.mask v j)
      simp only [f,insertBody,Matrix.of_apply,h,ite_false]
      exact (hi.mask i j).budget (Nat.zero_le _)
    exact fun j ↦ (hi.body j).budget (Nat.zero_le _)
  have ht := hg.subst f
  rw [show pull f {fun X ↦ g X.1} = {test u v g} from Set.image_singleton] at ht
  exact Builds.series (bundle hf) ht

end Gates

local notation "R" => Tensor.width
variable (D : Coefficients) (k : ℕ)

def check (M : Sampler.Mask k) := decide (score M (D k M) (first k) (second k)
  (2^levelAt k) (narrowPrecision k) ≤ precision k)

def trial := test (first k) (second k) (check D k)

theorem law (hk : Ready k) :
    passRate (issue D) k = 2 * LearningWithErrors.realAdvantage
      (binary (dimension k) (R k) (narrow k)) (fun X ↦ pure (trial D k X)) := by
  have hg := gap (first k) (second k) (narrow k) (check D k) (distinct k) (by
    intro s hs A e he
    have hb (t) : mag (e t) ≤ narrowPrecision k :=
      narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
        _ _ e he t)
    let M := insertBody (first k) (second k) (A,binaryEmbed s ᵥ* A + e)
    have ht := reject A (D k M) (first k) (second k) (2^levelAt k) (narrowPrecision k)
      (distinct k) s hs e hb (margins hk).2
    have hh := (margins hk).1
    unfold check
    exact decide_eq_false (fun h ↦ hh.not_ge (ht.trans (Nat.mul_le_mul_left _ h))))
  have hp : Pr[= true | check D k <$> ($ᵗ Sampler.Mask k)].toReal = passRate (issue D) k := by
    rw [probOutput_map,passRate]
    have he : (fun M ↦ check D k M = true) = passes (issue D) k := by
      funext M
      simp only [check,decide_eq_true_eq,Sampler.valid]
    rw [he]
  rw [hp] at hg
  rw [advantage_eq_boolDistAdvantage]
  have ht := congrArg abs hg
  rw [abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ passRate (issue D) k from ENNReal.toReal_nonneg),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  exact ht.symm

noncomputable def budget (B : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  (dimPoly+1)*widthPoly*w*(w*(4*w+2)) + testPoly B

theorem cost (B : Polynomial ℕ)
    (h : ∀ t, Has (Gates.Plan.src k (R k)) (width k) (fun x ↦ D k x.1 t) (B.eval k)) :
    Builds (Gates.Plan.src k (R k)) {trial D k} ((budget B).eval k) := by
  rw [budget,Polynomial.eval_add,test_eval]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_ofNat,dim_eval,width_eval]
  have hq : modulus k = 2^width k := by unfold modulus; rfl
  exact gates _ _ hq (check D k)
    (Accept.compare (first k) (second k) (2^levelAt k) (narrowPrecision k) (D k) h hq (precision k))

theorem enough : R k ≤ count k := by
  unfold count
  rw [← rowPolynomial_eval]
  simp only [rowPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat,Tensor.width]
  have hn := Tensor.dim_eq k
  unfold scale at hn
  rw [← hn]
  have h := dimension_ge k
  have ht : 3*(scale k ^ 2 * dimension k) ≤ dimension k * ((dimension k+1)*scale k^2) := by
    rw [show 3*(scale k ^ 2 * dimension k) = dimension k * (3*scale k^2) by ring]
    gcongr
    omega
  unfold scale at *
  omega

variable {a : ℕ → ℕ}

theorem negligible_rate (hl : HardAt a) (hs : SmallDigits D) :
    negligible (fun j ↦ ENNReal.ofReal (passRate (issue D) j)) := by
  obtain ⟨B,hB⟩ := hs
  have ht (j : ℕ) : ∃ f, Builds (sources a j) {f} ((budget B).eval j) ∧
      (Ready j → Builds (Gates.Plan.src j (R j)) {trial D j} ((budget B).eval j) →
        passRate (issue D) j = 2 * expense a j f) := by
    by_cases h : Builds (Gates.Plan.src j (R j)) {trial D j} ((budget B).eval j)
    · have hr : R j ≤ a j + count j := (enough j).trans (Nat.le_add_left _ _)
      have he := Triangle.FreeMask.Extract.HighRow.Gates.extend
        (a j + count j - R j) (narrow j) (trial D j) h
      rw [Nat.add_sub_of_le hr] at he
      obtain ⟨g,hg,he⟩ := he
      exact ⟨g,hg,fun hj _ ↦ by rw [law D j hj,he]; rfl⟩
    exact ⟨fun _ ↦ false,.budget (.constant _ _) (Nat.zero_le _),fun _ h' ↦ (h h').elim⟩
  choose f hf he using ht
  have hn := hl _ f hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [eventually_ready,hB] with j hj hb
  rw [he j hj (cost D j B hb),two_mul]

theorem exclude (hl : HardAt a) (hs : SmallDigits D) (P : Polynomial ℕ) :
    ¬∀ᶠ j in Filter.atTop, 1 ≤ ((P.eval j : ℕ) : ℝ) * passRate (issue D) j := by
  intro hp
  have hz := negligible_polynomial_mul (negligible_rate D hl hs) P 0
  simp only [pow_zero,one_mul] at hz
  obtain ⟨j,hj,h⟩ := ((hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))).and hp).exists
  change ((P.eval j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (passRate (issue D) j) < 1 at hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_lt_one] at hj
  exact hj.not_ge h

theorem no_grid (hl : HardAt a) (P B : Polynomial ℕ) (F : Grid.Solver)
    (hs : Grid.Efficient F) : ¬∀ᶠ j in Filter.atTop, Grid.Dense F P B j := by
  intro hp
  obtain ⟨D,hD⟩ := Grid.advice F P B hp
  exact exclude _ hl (Grid.efficient F D hs) _ (Grid.transfer F P B D hD)

theorem no_structured (hl : HardAt a) (P B : Polynomial ℕ) (F : Grid.Low.Routine P B)
    (hs : Grid.Low.Efficient P B F) :
    ¬∀ᶠ j in Filter.atTop, Grid.Structured.Frequent P B F j := by
  intro hp
  have hd : ∀ᶠ j in Filter.atTop, Grid.Low.Dense P B F j := by
    filter_upwards [hp] with j hj
    exact (Grid.Structured.frequent_iff P B F j).mp hj
  obtain ⟨D,hD⟩ := Grid.Low.advice P B F hd
  exact exclude _ hl (Grid.Low.efficient P B F D hs) _ (Grid.Low.transfer P B F D hD)

theorem no_thirds (hl : HardAt a) (P B : Polynomial ℕ) (F : Third.Search)
    (hs : Third.BankSize F) :
    ¬∀ᶠ j in Filter.atTop, 1 ≤ ((P.eval j : ℕ) : ℝ) * Third.rate F B j := by
  intro hp
  apply exclude _ hl (Third.digits_size F hs) P
  filter_upwards [hp, Third.fits_eventually B] with j hj hb
  refine hj.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold Third.rate passRate
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro M _ hM
  apply (Sampler.valid _ _ _).mpr
  exact (Third.score_le M (F j M) (first j) (second j) (2^levelAt j)
    (show modulus j = 2^(scale j ^ 2) by unfold modulus; rfl) hM.1 hM.2 _).trans hb

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Barrier
