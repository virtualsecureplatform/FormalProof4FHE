import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCappedBasin

/-! # Residual game with unrestricted sampler probabilities -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.CappedResidual
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)

open CappedIteration (share)
open Eliminate.Sampler.Gates (Generator Small)
open Feedback.Basin (update)
open SplitMenu (matchAt)
open Eliminate.Sampler (nn)

variable (f : Guess k) {l : ℕ} (q : Fin (l+1) → Plan k) (H : Fin (l+1) → Guess k)


variable (p : Plan k) (t : ℕ) (r : Generator k)

noncomputable def charge (x : Sample k) :=
  CappedIteration.weight k p f r x + share k p f t x

theorem positive (x : Sample k) : 0 ≤ charge k f p t r x := by
  exact add_nonneg (Eliminate.Sampler.Capped.nonneg _ _ _ (nn _ _)) (Eliminate.Sampler.Capped.nonneg _ _ _ (nn _ _))

theorem necessary (x : Sample k) {m : ℕ} (hw : f (save (x.2 + actual k x)) = x.1)
  (hm : (m:ℝ) * charge k f p t r x < 1) :
  ¬CappedBasin.Reached k p f t x m ∧ (m:ℝ) * SamplerResidual.weight k p f r x < 1 := by
  constructor
  · intro h
    apply not_lt_of_ge (CappedBasin.paid k p f t x m hw h)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (show 0 ≤ CappedIteration.weight k p f r x from
        Eliminate.Sampler.Capped.nonneg _ _ _ (nn _ _))) (Nat.cast_nonneg _)) hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((Eliminate.Sampler.Capped.dominates _ _ _).trans
    (le_add_of_nonneg_right (show 0 ≤ share k p f t x from
      Eliminate.Sampler.Capped.nonneg _ _ _ (nn _ _)))) (Nat.cast_nonneg _)) hm

noncomputable def rate (b d m : ℕ) :=
  expectation (source k) fun y ↦
    if ((((DegreeBound.Remains k f y p t r b d m ∧ DegreeBound.Rare k f y d) ∧
        InterpolationBound.Sparse k p f d y) ∧ ¬Eliminate.ParitySpace.SmallImage (update k p f y) d)
        ∧ ¬matchAt k f q H d y) ∧ (m:ℝ) * charge k f p t r y < 1 then
      reward k f y (actual k y) else 0

variable (F : ∀ j, Guess j) (hl : Hard dimension) (P R L : Polynomial ℕ)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
  (plans : ∀ j, Fin (L.eval j + 1) → Plan j)
  (helpers : ∀ j, Fin (L.eval j + 1) → Guess j)
  (hh : ∀ j i a, Builds (Circuit.wires j) {fun v ↦ helpers j i v a} (R.eval j))


theorem compare (b d m : ℕ) :
    rate k (F k) q H p t r b d m ≤ wins k (F k) ∧
    wins k (F k) - rate k (F k) q H p t r b d m ≤
      (wins k (F k) - SplitMenu.rate k (F k) q H p t r b d m) +
        m * expectation (source k) (charge k (F k) p t r) := by
  rw [Correction.diagonal,rate,SplitMenu.rate,← expectation_const_mul]
  constructor
  · apply Span.mono_E
    intro y
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro y
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (CappedResidual.positive k (F k) p t r y)
  by_cases h : (m:ℝ) * charge k (F k) p t r y < 1
  · simp only [h,and_true]
    exact le_add_of_nonneg_right hn
  simp only [h,and_false,ite_false]
  unfold reward
  split_ifs <;> linarith

variable (T B D M C : Polynomial ℕ) (plan : ∀ j, Plan j) (gen : ∀ j, Generator j)
  (hs : ∀ j, Small j (gen j) C)

include hl hf hh hs in
theorem negligible_loss :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (F j) (plans j) (helpers j) (plan j) (T.eval j) (gen j)
        (B.eval j) (D.eval j) (M.eval j))) := by
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ _ _ _ F _ _ _).2)
    (negligible_ofReal_add
      (SplitMenu.negligible_loss F hl P R L hf plans helpers hh T B D M C plan gen hs) ?_)
  refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add
    (CappedIteration.secure F plan P hl hf gen C hs)
    (CappedIteration.small F plan P hl hf T)) M)
  intro j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← expectation_add]
  exact le_rfl

/-- For each candidate, the analyst can choose the helper list, mask plans
and sampler after seeing the candidate circuit family. -/
def Residual : Prop :=
  ∀ (A : Polynomial ℕ) (G : ∀ j, Guess j),
    (∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (A.eval j)) →
    ∃ (R L : Polynomial ℕ) (q : ∀ j, Fin (L.eval j + 1) → Plan j)
      (H : ∀ j, Fin (L.eval j + 1) → Guess j),
      (∀ j i a, Builds (Circuit.wires j) {fun v ↦ H j i v a} (R.eval j)) ∧
      ∃ (T B D M C : Polynomial ℕ) (plan : ∀ j, Plan j) (gen : ∀ j, Generator j),
        (∀ j, Small j (gen j) C) ∧
        negligible (fun j ↦ ENNReal.ofReal (rate j (G j) (q j) (H j) (plan j) (T.eval j)
          (gen j) (B.eval j) (D.eval j) (M.eval j)))

include hl in
theorem circular_of_residual (hr : Residual) : Circular := by
  rw [circular_iff_oneWay hl]
  intro A G hg
  obtain ⟨V,Z,q',H',hh',T',B',D',M',C',p',g',hs',hn⟩ := hr A G hg
  refine negligible_of_le ?_ (negligible_ofReal_add hn
    (negligible_loss G hl A V Z hg q' H' hh' T' B' D' M' C' p' g' hs'))
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith

include hl in
theorem circular_iff : Circular ↔ Residual := by
  refine ⟨fun hc ↦ ?_,circular_of_residual hl⟩
  intro A G hg
  let q' : ∀ j, Plan j := fun _ _ ↦ false
  let g' : ∀ j, Generator j := fun _ _ _ _ ↦ false
  refine ⟨A,0,fun j _ ↦ q' j,fun j _ ↦ G j,fun j _ ↦ hg j,
    1,1,1,1,0,q',g',?_,?_⟩
  · intro j a i
    rw [Polynomial.eval_zero]
    exact .constant _ _
  refine negligible_of_le ?_ ((circular_iff_oneWay hl).mp hc A G hg)
  intro j
  exact ENNReal.ofReal_le_ofReal (compare j _ _ _ _ _ G _ _ _).1

include hl in
theorem binary_iff : BinarySearch.Secure ↔ Residual :=
  (BinarySearch.circular_iff hl).symm.trans (circular_iff hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.CappedResidual
