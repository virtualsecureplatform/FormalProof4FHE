import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackGates

/-! # Attraction to the true secret under repeated mask corrections -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Basin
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

/-- The mask relative to the true fixed point. The genuine bodies stay fixed. -/
def update (x : Sample k) (a : Secret k) :=
  f (save (x.2.1 + delta k p a - delta k p x.1,x.2.2 + Q x.1))

theorem correct (x : Sample k) :
    update k p f x x.1 = f (save (x.2 + actual k x)) := by
  rcases x with ⟨s,A,b⟩
  simp [update,actual]

noncomputable def reaches (a : Secret k) (x : Sample k) : ℝ :=
  if (update k p f x)^[t] a = x.1 then 1 else 0

noncomputable def mass (x : Sample k) := 𝔼 a, reaches k p f t a x

theorem nonneg (x : Sample k) : 0 ≤ mass k p f t x := by
  refine Finset.expect_nonneg fun a _ ↦ ?_
  unfold reaches
  split <;> norm_num

theorem translated (s : Secret k) (A : AType) (e : Body k) :
    update k p f (s,(A + delta k p s,binaryEmbed s ᵥ* (A + delta k p s) + e)) =
      step k p f (save (A,binaryEmbed s ᵥ* A + e)) := by
  funext a
  simp only [update,step,query,unpack,readView_storeTranscript,vecMul_add,identity]
  rw [add_right_comm A,add_sub_cancel_right,add_right_comm (binaryEmbed s ᵥ* A + _) e,
    add_assoc _ (-Q s) (Q s),neg_add_cancel,add_zero]

theorem law (a : Secret k) :
    expectation (source k) (reaches k p f t a) = Plain.chance k (run k p f a t) := by
  simp only [Plain.chance,Plain.score,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext s
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p s)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext e
  rw [Correction.output]
  simp only [reaches,run,Equiv.coe_addRight,translated]
  exact if_congr Iff.rfl rfl rfl

theorem average :
    expectation (source k) (mass k p f t) = 𝔼 a, Plain.chance k (run k p f a t) := by
  simp_rw [← law]
  simp only [mass,expectation,← Finset.mul_expect,Finset.expect_sum_comm]

variable (P T : Polynomial ℕ) (F : ∀ j, Guess j) (plan : ∀ j, Plan j)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
include hl hf

theorem small :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (mass j (plan j) (F j) (T.eval j)))) := by
  have he (j : ℕ) : ∃ a, expectation (source j) (mass j (plan j) (F j) (T.eval j)) ≤
      Plain.chance j (run j (plan j) (F j) a (T.eval j)) := by
    rw [average]
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (fun a ↦ Plain.chance j (run j (plan j) (F j) a (T.eval j))) Finset.univ_nonempty
    exact ⟨a,Finset.expect_le Finset.univ_nonempty ha⟩
  choose a ha using he
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ha j))
    (Plain.secure hl (Gates.budget P T) (fun j ↦ run j (plan j) (F j) (a j) (T.eval j)) ?_)
  intro j i
  rw [Gates.eval]
  exact Gates.output j _ _ (hf j) _ _ i

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Basin
