import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverValidate

/-! # Circuit mixtures for the complete randomized stored-key decoder -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Decode
open Tangent.Clique.Direct.Reorder.Block.Fixed (expand total)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Gates.Validation
open FormalProof4FHE.LWE.GSWOneCircular.Span hiding total

variable {X : Type} {S : Signals X} {b n m : ℕ}

theorem complement (P : ProbComp Bool) :
    Pr[= false | P].toReal = 1 - Sketch.accept P := by
  have h := total P
  rw [Fintype.sum_bool] at h
  unfold Sketch.accept
  linarith

theorem independent (F : X → Fin n → ProbComp Bool)
    (h : ∀ j, Mixture S (fun x ↦ F x j) b) :
    Decodes S (fun x ↦ Fin.mOfFn n (F x)) b := by
  unfold Mixture at h
  choose I inst p f hp h1 hf he using h
  let _ : ∀ j, Fintype (I j) := inst
  refine ⟨∀ j, I j,inferInstance,fun z ↦ ∏ j, p j (z j), fun z x j ↦ f j (z j) x,
    fun z ↦ Finset.prod_nonneg (fun j _ ↦ hp j (z j)),?_,fun z j ↦ hf j (z j),?_⟩
  · rw [← Fintype.prod_sum]
    simp only [h1,Finset.prod_const_one]
  intro x K
  have hb (j : Fin n) (t : Bool) : Pr[= t | F x j].toReal =
      ∑ i, p j i * Pr[= t | (pure (f j i x) : ProbComp Bool)].toReal := by
    cases t
    · simp only [complement,he, mul_sub,mul_one,Finset.sum_sub_distrib,h1]
    · exact he j x
  have hv (v : Fin n → Bool) : Pr[= v | Fin.mOfFn n (F x)].toReal =
      ∑ z : ∀ j, I j, (∏ j, p j (z j)) *
        Pr[= v | (pure (fun j ↦ f j (z j) x) : ProbComp (Fin n → Bool))].toReal := by
    rw [FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]
    simp_rw [hb]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases ht : v = fun j ↦ f j (z j) x
    · subst v
      simp
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
      rw [Finset.prod_eq_zero (Finset.mem_univ j)]
      · simp [probOutput_pure,ht]
      · simp [probOutput_pure,hj]
  rw [map_eq_bind_pure_comp]
  change Extrapolate.score _ (pure ∘ K) = _
  rw [expand]
  simp_rw [hv,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← expand]
  simp [Extrapolate.score,Sketch.accept]

theorem shared {I : Type} [Fintype I] (coins : ProbComp I)
    (F : I → X → ProbComp (Fin n → Bool)) (h : ∀ i, Decodes S (F i) b) :
    Decodes S (fun x ↦ coins >>= fun i ↦ F i x) b := by
  unfold Decodes at h
  choose J inst p f hp h1 hf he using h
  let _ : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun z ↦ Pr[= z.1 | coins].toReal * p z.1 z.2,
    fun z ↦ f z.1 z.2,fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hp _ _),?_,
    fun z ↦ hf _ _,?_⟩
  · simp only [Fintype.sum_sigma,← Finset.mul_sum,h1,mul_one,total]
  intro x K
  rw [map_bind]
  change Extrapolate.score coins (fun i ↦ K <$> F i x) = _
  simp only [expand,he,Fintype.sum_sigma,mul_assoc,← Finset.mul_sum]

theorem random {I : Type} [Fintype I] (coins : ProbComp I)
    (F : I → X → ProbComp Bool) (h : ∀ i, Mixture S (F i) b) :
    Mixture S (fun x ↦ coins >>= fun i ↦ F i x) b := by
  unfold Mixture at h
  choose J inst p f hp h1 hf he using h
  let _ : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun z ↦ Pr[= z.1 | coins].toReal * p z.1 z.2,
    fun z ↦ f z.1 z.2,fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hp _ _),?_,
    fun z ↦ hf _ _,?_⟩
  · simp only [Fintype.sum_sigma,← Finset.mul_sum,h1,mul_one,total]
  intro x
  change Extrapolate.score coins (fun i ↦ F i x) = _
  simp only [expand,he,Fintype.sum_sigma,mul_assoc,← Finset.mul_sum]

theorem budget {F : X → ProbComp Bool} (h : Mixture S F b) {c : ℕ} (hc : b ≤ c) :
    Mixture S F c := by
  obtain ⟨I,inst,p,f,hp,h1,hf,he⟩ := h
  exact ⟨I,inst,p,f,hp,h1,fun i ↦ (hf i).budget hc,he⟩

theorem signed {A B : X → ProbComp Bool} (ha : Mixture S A b) (hb : Mixture S B b) :
    Mixture S (fun x ↦ BinaryGuessCheck.signedChoice (A x) (B x)) (b+1) := by
  refine random ($ᵗ Bool) (fun t x ↦ if t then A x else (! ·) <$> B x) ?_
  rintro (_|_)
  · obtain ⟨I,inst,p,f,hp,h1,hf,he⟩ := hb
    refine ⟨I,inst,p,fun i x ↦ !(f i x),hp,h1,
      fun i ↦ combine (hf i) (.constant _ false) (fun y _ ↦ !y),?_⟩
    intro x
    have ht (P : ProbComp Bool) : Sketch.accept ((! ·) <$> P) = 1 - Sketch.accept P := by
      unfold Sketch.accept
      rw [probOutput_map]
      rw [show (fun x : Bool ↦ (!x) = true) = (fun x ↦ x = false) by
        funext x; cases x <;> simp,probEvent_eq_eq_probOutput]
      exact complement P
    have hu (y : Bool) : Sketch.accept (pure (!y)) = 1 - Sketch.accept (pure y) := by
      cases y <;> simp [Sketch.accept]
    simp only [Bool.false_eq_true,ite_false,ht,hu,he,mul_sub,mul_one,Finset.sum_sub_distrib,h1]
  · exact budget ha (by omega)

theorem recover_size {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]
    (F : X → G → ProbComp Bool) (basis : Fin n → G)
    (h : ∀ y, Mixture S (fun x ↦ F x y) b) {c : ℕ} (hc : voteCost m (b+1) ≤ c) :
    Decodes S (fun x ↦ recover m (F x) basis) c := by
  refine shared ($ᵗ Seed G m) (fun R x ↦ ($ᵗ Advice m) >>= fun t ↦
    decode m (F x) basis R t.1 t.2) ?_
  intro R
  refine shared ($ᵗ Advice m) (fun t x ↦ decode m (F x) basis R t.1 t.2) ?_
  intro t
  refine independent (fun x i ↦ output m (F x) R t.1 t.2 (basis i)) ?_
  intro i
  have hd := independent (S := S) (fun x (j : Fin (2^m)) ↦ F x (atIndex R j + basis i))
    (fun _ ↦ h _)
  obtain ⟨I,inst,p,f,hp,h1,hf,he⟩ := hd
  exact ⟨I,inst,p,fun z x ↦ majority m t.2 (labelled m t.1 (f z x)),hp,h1,
    fun z ↦ (labelled_size t.1 t.2 (f z) (hf z)).budget hc,
    fun x ↦ he x (fun v ↦ majority m t.2 (labelled m t.1 v))⟩

open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
variable {q w : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "View" => StoredView g n p

def unpack (x : View) := readView g (maskingView g x)

def queryCost (n m w b : ℕ) := (n+1)*m*w*adder w + b

omit [NeZero q] in
theorem translated (hq : q = 2^w) {D : Observer g n p}
    (hd : Mixture (stored g p n w) D b) (z : Raw) :
    Mixture (stored g p n w) (fun x ↦ liftObserver g n p D (unpack g p x + z))
      (queryCost n M w b) := by
  let F := fun x : View ↦ unpack g p x + z
  have ht : BatchSize (stored g p n w) w F (adder w) := by
    have hu : BatchSize (stored g p n w) w (unpack g p) 0 := by
      constructor
      · intro i j
        apply Builds.wires
        rintro _ ⟨u,rfl⟩
        exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
      · intro j
        apply Builds.wires
        rintro _ ⟨u,rfl⟩
        exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
    constructor
    · intro i j
      exact (plus hq (hu.mask i j) (constant (z.1 i j))).budget (by omega)
    · intro j
      exact (plus hq (hu.body j) (constant (z.2 j))).budget (by omega)
  let G := fun x ↦ storeTranscript g (n := n) (p := p) (F x)
  have hg : Builds (stored g p n w) (pull G (stored g p n w)) ((n+1)*M*w*adder w) := by
    have he : pull G (stored g p n w) = pull F (batch q n M w) := by
      unfold stored pull G
      rw [Set.image_image]
      simp only [Function.comp_def,readView_storeTranscript]
    rw [he]
    exact bundle ht
  obtain ⟨I,inst,μ,f,hp,h1,hf,he⟩ := hd
  refine ⟨I,inst,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun x ↦ he (G x)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

open StoredParity (probe high rankOne)
theorem reply (hq : q = 2^w) {D : Observer g n p}
    (hd : Mixture (stored g p n w) D b) (a : ℕ) (v : Fin n → F₂) :
    Mixture (stored g p n w) (fun x ↦ StoredParity.predict a g p D x v)
      (queryCost n M w b + 1) := by
  let u := (Query.vectors n).symm v
  let K := liftObserver g n p D
  refine random ($ᵗ Fin (n+1)) (fun j x ↦ StoredParity.attempt a K u j (unpack g p x)) ?_
  intro j
  have ha : Mixture (stored g p n w) (fun x ↦ probe K u j (unpack g p x))
      (queryCost n M w b) := by
    unfold probe
    apply random
    intro R
    simp only [sub_eq_add_neg]
    exact translated g p hq hd (-rankOne u R,-((j.val : ZMod q) • R))
  have hb : Mixture (stored g p n w) (fun x ↦ probe (high a K) u j (unpack g p x))
      (queryCost n M w b) := by
    unfold probe high StoredParity.smear
    apply random
    intro R
    apply random
    intro T
    simp only [sub_eq_add_neg,add_assoc]
    exact translated g p hq hd (-rankOne u R,-((j.val : ZMod q) • R) + (2:ZMod q)^a • T)
  unfold StoredParity.attempt Overlap.choose
  cases Overlap.parity j
  · exact signed hb ha
  · exact signed ha hb

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def queryPoly (B : Polynomial ℕ) :=
  let d := Tangent.Clique.Direct.Flip.Original.size
  let w := (Polynomial.X + 1)^2
  (d+1)*rowPolynomial*w*(w*(4*w+2)) + B + 1

theorem query_eval (B : Polynomial ℕ) (k : ℕ) :
    (queryPoly B).eval k = queryCost (dimension k) (count k) (width k) (B.eval k) + 1 := by
  simp only [queryPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
  rfl

variable (O : ∀ k, ViewObserver k)

theorem decoder {B : Polynomial ℕ} (hd : Small O B) : DecoderSize O := by
  intro j
  refine ⟨votePoly j (queryPoly B),Filter.Eventually.of_forall fun k ↦ ?_⟩
  have hc := vote_bound j k (queryPoly B)
  rw [query_eval] at hc
  exact recover_size (StoredParity.predict (cutoff k) (native k) (publicSamples k) (O k))
    Query.basis (reply (native k) (publicSamples k)
      (show modulus k = 2^width k by unfold modulus; rfl) (hd k) (cutoff k)) hc

theorem validator_size {B : Polynomial ℕ} (hd : Small O B) : ValidatorSize O :=
  validated O (decoder O hd)

theorem compiled_tests {r : ℕ → ℕ} {B : Polynomial ℕ} (hd : Small O B)
    (C : ∀ k, WeakCompiler.Plan k (r k)) (hc : PlanSize (rows := r) C) :
    Tests (a := r) O C :=
  tests O C hc (validator_size O hd)

theorem circular_of_plan {r : ℕ → ℕ} {B : Polynomial ℕ} (hl : HardAt r)
    (hd : Small O B) (C : ∀ k, WeakCompiler.Plan k (r k)) (P : Polynomial ℕ)
    (hp : Enough C P) (hc : PlanSize (rows := r) C) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  IntervalCover.Circuit.circular O hl hd C P hp (compiled_tests O hd C hc)

section Planted
open Tensor.Frame Tensor.Frame.Uniform Tensor.Frame.Systematic Tensor.Frame.Divisor
open Tensor.Frame.Target Tensor.Frame.Target.Planted

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (Tensor.widthPoly.eval k) →
    Proposal (dimension k) (Tensor.widthPoly.eval k))

set_option maxHeartbeats 600000 in
theorem circular {B : Polynomial ℕ} (hl : HardAt Gates.helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (hc : PlanSize (rows := Gates.helpers) (planAt P A)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Gates.Validation.circular O P A hl hd hs hc (decoder O hd)

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Decode
