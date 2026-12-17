import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackAttraction

/-! # Recovering coordinates through successive sets of mask entries -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Chain
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)


open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)
open Feedback.Gates (run)

variable (p : Plan k) (f : Guess k) (t : ℕ)


open Feedback.Basin (update reaches mass)


open BinaryTemplates (Agree)

def known (T : Finset (Fin N)) (c : Bool) (u : Monomial N) (i : Fin N) : Prop :=
  match u with
  | .quadratic l r => if c then i ≠ l ∨ r ∈ T else i ≠ r ∨ l ∈ T
  | _ => True

def visible (T : Finset (Fin N)) (i : Fin N) (j : Fin M) : Prop :=
  known k T (p j) (shape (native k) N (publicSamples k) j) i

theorem unchanged (T : Finset (Fin N)) (s a : Secret k) (ha : Agree s T a)
    (i : Fin N) (j : Fin M) (h : visible k p T i j) :
    delta k p a i j = delta k p s i j := by
  simp only [delta,of_apply]
  unfold visible at h
  cases hu : shape (native k) N (publicSamples k) j with
  | zero => rfl
  | linear l => rfl
  | quadratic l r =>
    cases hc : p j <;> simp only [hu,hc,known,ite_true,Bool.false_eq_true,ite_false] at h
    · rcases h with h | h
      · simp [column,Pi.single_eq_of_ne h]
      simp [column,ha l h]
    rcases h with h | h
    · simp [column,Pi.single_eq_of_ne h]
    simp [column,ha r h]

/-- At each stage the previous coordinates suffice to determine the next set.
    The stages and all tests are local to the actual successful input. -/
def Forces (x : Sample k) (T U : Finset (Fin N)) : Prop :=
  ∀ A : AType, (∀ i j, visible k p T i j → A i j = x.2.1 i j) →
    Agree x.1 U (f (save (A,x.2.2 + Q x.1)))

def Certified (d : ℕ) (x : Sample k) : Prop :=
  ∃ C : ℕ → Finset (Fin N), 2^(C 0).card ≤ d ∧ C t = Finset.univ ∧
    ∀ r < t, Forces k p f x (C r) (C (r+1))

theorem advance (x : Sample k) (T U : Finset (Fin N)) (h : Forces k p f x T U)
    (a : Secret k) (ha : Agree x.1 T a) : Agree x.1 U (update k p f x a) := by
  refine h _ fun i j hj ↦ ?_
  simp only [Matrix.sub_apply,Matrix.add_apply,unchanged k p T x.1 a ha i j hj,add_sub_cancel_right]

theorem final_value (x : Sample k) (C : ℕ → Finset (Fin N))
    (hc : C t = Finset.univ) (hr : ∀ r < t, Forces k p f x (C r) (C (r+1)))
    (a : Secret k) (ha : Agree x.1 (C 0) a) :
    (update k p f x)^[t] a = x.1 := by
  have he (r : ℕ) (h : r ≤ t) : Agree x.1 (C r) ((update k p f x)^[r] a) := by
    induction r with
    | zero => exact ha
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact advance k p f x _ _ (hr r h) _ (ih (by omega))
  funext i
  exact he t le_rfl i (by rw [hc]; exact Finset.mem_univ _)

theorem large (x : Sample k) (d : ℕ) (h : Certified k p f t d x) :
    1 ≤ (d:ℝ) * Basin.mass k p f t x := by
  obtain ⟨C,hd,hc,hr⟩ := h
  have hl : (1/2:ℝ)^(C 0).card ≤ Basin.mass k p f t x := by
    have he : (1/2:ℝ)^(C 0).card = 𝔼 a, (1 - BinaryTemplates.miss x.1 (C 0) a) := by
      rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
        BinaryTemplates.rate,sub_sub_cancel]
    rw [he]
    refine Finset.expect_le_expect fun a _ ↦ ?_
    unfold BinaryTemplates.miss reaches
    split
    next ha => rw [ite_eq_left (final_value k p f t x C hc hr a ha)]; norm_num
    split <;> norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  rw [one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
  exact_mod_cast hd

variable (F : ∀ j, Guess j) (P T D : Polynomial ℕ) (plan : ∀ j, Plan j)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
include hl hf

theorem secure (hc : ∀ j (x : Sample j), F j (storeTranscript (native j) (x.2 + actual j x)) = x.1 →
    Certified j (plan j) (F j) (T.eval j) (D.eval j) x) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_le ?_ (Attraction.cost F P T D plan hl hf)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Correction.diagonal,← expectation_const_mul]
  apply Span.mono_E
  intro x
  unfold reward
  split
  next h => exact large j _ _ _ _ _ (hc j x h)
  exact mul_nonneg (Nat.cast_nonneg _) (Basin.nonneg j _ _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Chain
