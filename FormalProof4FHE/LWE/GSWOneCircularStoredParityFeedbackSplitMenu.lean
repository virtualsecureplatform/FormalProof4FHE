import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSplitBound

/-! # Removing successful decompositions selected separately on each draw -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.SplitMenu
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)





open Eliminate.Split.Cost (sumGuess sumSize)
open Eliminate.Sampler.Gates (Generator Small)
open Feedback.Basin (update)
open SplitBound (Applies rewardPart)

variable (f : Guess k) {l : ℕ} (q : Fin (l+1) → Plan k) (H : Fin (l+1) → Guess k)

def matchAt (d : ℕ) (x : Sample k) : Prop :=
  ∃ i, Applies k (q i) (H i) (sumGuess k (H i) f) d x

noncomputable def total (d : ℕ) (x : Sample k) :=
  ∑ i, rewardPart k (q i) (H i) (sumGuess k (H i) f) d x

theorem paid (d : ℕ) (x : Sample k) (hm : matchAt k f q H d x) :
    reward k f x (actual k x) ≤ total k f q H d x := by
  obtain ⟨i,hi⟩ := hm
  have he : sumGuess k (H i) (sumGuess k (H i) f) = f := by
    funext v
    exact Eliminate.ParitySpace.cancel _ _
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j ↦ rewardPart k (q j) (H j) (sumGuess k (H j) f) d x)
    (fun j _ ↦ ?_) (Finset.mem_univ i))
  · rw [rewardPart,ite_eq_left hi,he]
  unfold rewardPart reward
  split_ifs <;> norm_num

variable (F : ∀ j, Guess j) (hl : Hard dimension) (P R L : Polynomial ℕ)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
  (plans : ∀ j, Fin (L.eval j + 1) → Plan j)
  (helpers : ∀ j, Fin (L.eval j + 1) → Guess j)
  (hh : ∀ j i a, Builds (Circuit.wires j) {fun v ↦ helpers j i v a} (R.eval j))

include hl hf hh in
theorem secure (D : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (total j (F j) (plans j) (helpers j) (D.eval j)))) := by
  let score := fun j i ↦ expectation (source j) (rewardPart j (plans j i)
    (helpers j i) (sumGuess j (helpers j i) (F j)) (D.eval j))
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (score j) Finset.univ_nonempty
  have hs := SplitBound.secure (fun j ↦ helpers j (a j))
    (fun j ↦ sumGuess j (helpers j (a j)) (F j)) (fun j ↦ plans j (a j))
    hl R (R+P+1) (fun j ↦ hh j _) (fun j ↦ sumSize j _ _ (hh j _) (hf j)) D
  refine negligible_of_le ?_ (negligible_polynomial_mul hs (L+1))
  intro j
  have he : expectation (source j) (total j (F j) (plans j) (helpers j) (D.eval j)) =
      ∑ i, score j i := by
    simp only [score,total,expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (ha j))).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    Polynomial.eval_add,Polynomial.eval_one]

variable (p : Plan k) (t : ℕ) (r : Generator k)

noncomputable def rate (b d m : ℕ) :=
  expectation (source k) fun y ↦
    if (((DegreeBound.Remains k f y p t r b d m ∧ DegreeBound.Rare k f y d) ∧
        InterpolationBound.Sparse k p f d y) ∧ ¬Eliminate.ParitySpace.SmallImage (update k p f y) d)
        ∧ ¬matchAt k f q H d y then reward k f y (actual k y) else 0

theorem compare (b d m : ℕ) :
    rate k (F k) q H p t r b d m ≤ wins k (F k) ∧
    wins k (F k) - rate k (F k) q H p t r b d m ≤
      (wins k (F k) - ParityBound.rate k p (F k) t r b d m) +
        expectation (source k) (total k (F k) q H d) := by
  rw [Correction.diagonal,rate,ParityBound.rate]
  constructor
  · apply Span.mono_E
    intro y
    unfold reward
    split_ifs <;> norm_num
  simp only [← SquaredBias.expectation_sub,← expectation_add]
  apply Span.mono_E
  intro y
  have hn : 0 ≤ total k (F k) q H d y := by
    apply Finset.sum_nonneg
    intro i _
    unfold rewardPart reward
    split_ifs <;> norm_num
  by_cases hm : matchAt k (F k) q H d y
  · have hw := paid k _ q H d y hm
    simp only [hm,not_true_eq_false,and_false,ite_false]
    split <;> linarith
  simp only [hm,not_false_eq_true,and_true]
  exact le_add_of_nonneg_right hn

variable (T B D M C : Polynomial ℕ) (plan : ∀ j, Plan j) (gen : ∀ j, Generator j)
  (hs : ∀ j, Small j (gen j) C)

include hl hf hh hs in
theorem negligible_loss :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j) -
      rate j (F j) (plans j) (helpers j) (plan j) (T.eval j) (gen j)
        (B.eval j) (D.eval j) (M.eval j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ _ F _ _ _ _ _ _).2)
    (negligible_ofReal_add (ParityBound.negligible_loss F plan hl P hf T B D M C gen hs)
      (secure F hl P R L hf plans helpers hh D))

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
  exact ENNReal.ofReal_le_ofReal (compare j _ _ G _ _ _ _ _ _).1

include hl in
theorem binary_iff : BinarySearch.Secure ↔ Residual :=
  (BinarySearch.circular_iff hl).symm.trans (circular_iff hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.SplitMenu
