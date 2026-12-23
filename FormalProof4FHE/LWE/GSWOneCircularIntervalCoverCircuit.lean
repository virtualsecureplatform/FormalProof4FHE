import FormalProof4FHE.LWE.GSWOneCircularHintGramFixedRow
import FormalProof4FHE.LWE.GSWOneCircularReorderHardness
import FormalProof4FHE.LWE.GSWOneCircularTangentJoint

/-! # Ordinary binary LWE circuits for the zero branch at the reusable parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit
open GSWSampling GSWStoredSecurityView GSWMixedStoredView GSWQuadraticPreimage
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

theorem randomized {X Y I : Type} [Fintype I] {S : Signals X} {T : Signals Y}
    (coins : ProbComp I) (prepare : I → X → Y) (D : Y → ProbComp Bool) {a b : ℕ}
    (hp : ∀ z, Builds S (pull (prepare z) T) a) (hd : Mixture T D b) :
    Mixture S (fun x ↦ coins >>= fun z ↦ D (prepare z x)) (a+b) := by
  obtain ⟨J,inst,p,f,hp₀,hp₁,hf,he⟩ := hd
  refine ⟨I × J,inferInstance,fun i ↦ Pr[= i.1 | coins].toReal * p i.2,
    fun i x ↦ f i.2 (prepare i.1 x),fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (hp₀ _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,hp₁,mul_one,total]
  · intro i
    have ht := (hf i.2).subst (prepare i.1)
    rw [show pull (prepare i.1) {f i.2} = {f i.2 ∘ prepare i.1} from Set.image_singleton] at ht
    exact .series (hp i.1) ht
  · intro x
    rw [Fintype.sum_prod_type]
    change Extrapolate.score coins (fun z ↦ D (prepare z x)) = _
    simp only [expand,he,mul_assoc,← Finset.mul_sum]

variable {q n w : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p r : ℕ)
local notation "M" => errorCount g n p
local notation "Wide" => BatchTranscript (ZMod q) n (r+M)
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Noise" => Fin M → ZMod q

def offset (z : Noise) (x : Wide) : StoredView g n p :=
  let y := (splitEquiv (ZMod q) n r M x).2
  storeTranscript g (y.1,y.2 + z)

omit [NeZero q] in
theorem prepare (hq : q = 2^w) (z : Noise) :
    Builds (batch q n (r+M) w) (pull (offset g p r z) (stored g p n w)) (M*w*w) := by
  let S := batch q n (r+M) w
  let f (i : Fin M × Fin w) := fun x : Wide ↦
    (word w (x.2 (Fin.natAdd r i.1) + z i.1)).getLsbD i.2.val
  have hf (i : Fin M × Fin w) : Builds S {f i} w :=
    add (S := S) hq (fun x ↦ x.2 (Fin.natAdd r i.1)) (z i.1)
      (fun v hv ↦ single (S := S) ⟨(none,Fin.natAdd r i.1,⟨v,hv⟩),rfl⟩) i.2
  have hb : Builds S (Set.range f) (M*w*w) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using bank f hf
  have h := Builds.parallel (Builds.wires (Set.Subset.rfl (s := S))) hb
  rw [zero_add] at h
  have hw : pull (offset g p r z) (stored g p n w) ⊆ S ∪ Set.range f := by
    unfold stored pull batch offset
    rw [Set.image_image,← Set.range_comp]
    simp only [Function.comp_def,readView_storeTranscript]
    rintro _ ⟨⟨i,j,t⟩,rfl⟩
    cases i with
    | none => exact Or.inr ⟨(j,t),rfl⟩
    | some i => exact Or.inl ⟨(some i,Fin.natAdd r j,t),rfl⟩
  simpa using Builds.series h (.wires hw)

variable (D : Observer g n p) (extra : ProbComp (ZMod q))

theorem compile (hq : q = 2^w) {b : ℕ} (hd : Mixture (stored g p n w) D b) :
    Mixture (batch q n (r+M) w)
      (Joint.run (fun (_ : BatchTranscript (ZMod q) n r) ↦
        NoiseFlooding.reduction extra (liftObserver g n p D))) (M*w*w+b) := by
  have hc := randomized (ProbComp.sampleIID M extra) (offset g p r) D
    (prepare g p r hq) hd
  have he : Joint.run (fun (_ : BatchTranscript (ZMod q) n r) ↦
        NoiseFlooding.reduction extra (liftObserver g n p D)) =
      (fun x : Wide ↦ ProbComp.sampleIID M extra >>= fun z ↦ D (offset g p r z x)) := by
    funext x
    simp only [Joint.run,Function.uncurry,NoiseFlooding.reduction,NoiseFlooding.flood,
      bind_assoc,pure_bind,liftObserver,offset]
  rw [he]
  exact hc

variable (χ : ProbComp (ZMod q))

theorem fixed_test (hq : q = 2^w) {b : ℕ} (hd : Mixture (stored g p n w) D b) :
    ∃ f : Wide → Bool, Builds (batch q n (r+M) w) {f} (M*w*w+b) ∧
      LearningWithErrors.realAdvantage (binary n M χ)
        (NoiseFlooding.reduction extra (liftObserver g n p D)) ≤
      LearningWithErrors.realAdvantage (binary n (r+M) χ) (fun x ↦ pure (f x)) := by
  let L := binary n (r+M) χ
  obtain ⟨f,hf,h⟩ := fix _ (compile g p r D extra hq hd)
    (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  refine ⟨f,hf,?_⟩
  unfold L at h
  rw [Joint.right] at h
  rw [advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  exact h

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Input (a : ℕ → ℕ) (k : ℕ) :=
  BatchTranscript (ZMod (modulus k)) (dimension k) (a k + count k)

def sources (a : ℕ → ℕ) (k : ℕ) : Signals (Input a k) :=
  batch (modulus k) (dimension k) (a k + count k) (width k)

noncomputable def expense (a : ℕ → ℕ) (k : ℕ) (f : Input a k → Bool) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (a k + count k) (narrow k))
    (fun x ↦ pure (f x))

/-- Ordinary narrow binary LWE, with the same number of rows in both tests. -/
def HardAt (a : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℕ) (f : ∀ k, Input a k → Bool),
    (∀ k, Builds (sources a k) {f k} (P.eval k)) →
    negligible (fun k ↦ ENNReal.ofReal (expense a k (f k)))

theorem hard_double : HardAt count ↔ Hard dimension := Iff.rfl

noncomputable def zeroBudget (P : Polynomial ℕ) :=
  rowPolynomial * (Polynomial.X + 1)^2 * (Polynomial.X + 1)^2 + P

theorem zeroBudget_eval (P : Polynomial ℕ) (k : ℕ) :
    (zeroBudget P).eval k = count k * width k * width k + P.eval k := by
  simp only [zeroBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval]
  rfl

variable {a : ℕ → ℕ} {P : Polynomial ℕ} (O : ∀ k, ViewObserver k)

theorem zero (hl : HardAt a) (hd : Small O P) :
    negligible (fun k ↦ ENNReal.ofReal (zeroGap O k)) := by
  have ht (k : ℕ) : ∃ f : Input a k → Bool,
      Builds (sources a k) {f} ((zeroBudget P).eval k) ∧ zeroGap O k ≤ expense a k f := by
    rw [zeroBudget_eval]
    exact fixed_test (native k) (publicSamples k) (a k) (O k) (noise k) (narrow k)
      (show modulus k = 2^width k by unfold modulus width; rfl) (hd k)
  choose f hf hu using ht
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hu k)) (hl (zeroBudget P) f hf)

def Efficient (A : ∀ k, Input a k → ProbComp Bool) : Prop :=
  ∃ Q : Polynomial ℕ, ∀ᶠ k in Filter.atTop, Mixture (sources a k) (A k) (Q.eval k)

theorem bound_of_efficient (hl : HardAt a) (A : ∀ k, Input a k → ProbComp Bool)
    (h : Efficient (a := a) A) :
    negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (dimension k) (a k + count k) (narrow k)) (A k))) := by
  obtain ⟨Q,hq⟩ := h
  have ht (k : ℕ) : ∃ f : Input a k → Bool, Builds (sources a k) {f} (Q.eval k) ∧
      (Mixture (sources a k) (A k) (Q.eval k) →
        LearningWithErrors.realAdvantage
          (binary (dimension k) (a k + count k) (narrow k)) (A k) ≤ expense a k f) := by
    by_cases hm : Mixture (sources a k) (A k) (Q.eval k)
    · let L := binary (dimension k) (a k + count k) (narrow k)
      obtain ⟨f,hf,he⟩ := fix _ hm (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
      refine ⟨f,hf,fun _ ↦ ?_⟩
      rw [expense,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
      exact he
    exact ⟨fun _ ↦ false,.budget (.constant _ _) (Nat.zero_le _),fun h ↦ (hm h).elim⟩
  choose f hf he using ht
  refine negligible_of_eventuallyLE ?_ (hl Q f hf)
  filter_upwards [hq] with k hk
  exact ENNReal.ofReal_le_ofReal (he k hk)

open WeakCompiler (Plan candidate)

def Tests (C : ∀ k, Plan k (a k)) : Prop :=
  ∀ j, Efficient (a := a) (IntervalCover.reduction C (candidate O j))

theorem compiled (hl : HardAt a) (C : ∀ k, Plan k (a k)) (ht : Tests (a := a) O C) (j : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (binaryGap C (candidate O j) k)) :=
  bound_of_efficient hl _ (ht j)

theorem circular (hl : HardAt a) (hd : Small O P) (C : ∀ k, Plan k (a k))
    (B : Polynomial ℕ) (hp : Enough C B) (ht : Tests (a := a) O C) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  IntervalCover.circular C O B hp (zero O hl hd) (compiled O hl C ht)

end Family

section Proposal
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters WeakCompiler
open Hint.Gram.Moment Hint.Gram.Moment.Divisor

noncomputable def helpers (P : Polynomial ℕ) (k : ℕ) := trials (Row.loss P) k * samples k

noncomputable def rowBound (P : Polynomial ℕ) :=
  (2*(Polynomial.X+1)^5)^2 * Row.loss P * Tensor.widthPoly + rowPolynomial

theorem polynomial_rows (P : Polynomial ℕ) :
    ∀ᶠ k in Filter.atTop, helpers P k + count k ≤ (rowBound P).eval k := by
  filter_upwards [Divisor.eventually_fits] with k hk
  simp only [rowBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,Tensor.width_eval,rowPolynomial_eval]
  unfold helpers trials
  apply Nat.add_le_add_right
  rw [Tensor.dim_eq]
  unfold scale
  exact Nat.mul_le_mul_left _ (Divisor.width_le hk)

noncomputable def proposalPlan (P : Polynomial ℕ) (F : ∀ k, Propose k)
    (z : ∀ k, Row.Fixed.Advice k) : ∀ k, WeakCompiler.Plan k (helpers P k) :=
  IntervalCover.plan (r := helpers P)
    (solver (r := samples) (Divisor.build (Row.Fixed.algorithm F z)) (Row.loss P))

theorem proposal_circular (F : ∀ k, Propose k) (P : Polynomial ℕ)
    (O : ∀ k, ViewObserver k) {B : Polynomial ℕ}
    (hl : HardAt (helpers P)) (hd : Small O B)
    (hp : ∀ᶠ k in Filter.atTop,
      1 ≤ ((P.eval k:ℕ):ℝ) * Pr[Row.works F k | $ᵗ Divisor.Input k].toReal)
    (ht : ∀ z, Tests (a := helpers P) O (proposalPlan P F z)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Row.Fixed.circular F P O hp (zero O hl hd) (fun z ↦ compiled O hl (proposalPlan P F z) (ht z))

end Proposal
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit
