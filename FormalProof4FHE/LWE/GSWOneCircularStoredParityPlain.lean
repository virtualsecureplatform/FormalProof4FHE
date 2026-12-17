import FormalProof4FHE.LWE.GSWOneCircularStoredParityCircuit

/-! # Whole-secret recovery on a homogeneous batch in the native layout -/
open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Plain
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (E : ℕ) (S : StoredView g n p → ProbComp (Bits n))
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Mat" => Matrix (Fin n) (Fin (errorCount g n p)) (ZMod q)
local notation "Vec" => Fin (errorCount g n p) → ZMod q
local notation "Key" => keygen (n := n) (p := p) g χ

def linear (A : Mat) (s : Bits n) := vecMul (binaryEmbed s) A

def check (X : Raw) (s : Bits n) := decide (∀ i,
  (LatticeCrypto.centeredRepr (X.2 i - linear g p X.1 s i)).natAbs ≤ E)

def validate (X : StoredView g n p) :=
  check g p E (readView g (maskingView g X)) <$> S X


noncomputable def score :=
  expectation (Pair.instanceDraw n M χ)
    (fun x ↦ Pr[= x.1 | S (storeTranscript g x.2)].toReal)

omit [NeZero q] in
theorem accept (A : Mat) (s : Bits n) (e : Vec)
    (he : ∀ i, (LatticeCrypto.centeredRepr (e i)).natAbs ≤ E) :
    (Pr[= s | S (storeTranscript g (A, linear g p A s + e))]).toReal ≤
      (Pr[= true | validate g p E S (storeTranscript g (A, linear g p A s + e))]).toReal := by
  rw [← RandomCheck.indicator, ← RandomCheck.indicator, validate, expectation_map,
    readView_storeTranscript]
  apply Span.mono_E
  intro t
  by_cases ht : t = s
  · subst t
    simp [check, he]
  · simp only [ite_eq_right ht]; split <;> norm_num

theorem real_le (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    score χ g p S ≤ (Pr[= true | zero g n p χ >>= validate g p E S]).toReal := by
  have he : evalDist (zero g n p χ >>= validate g p E S) =
      evalDist (Pair.instanceDraw n M χ >>= fun x ↦ validate g p E S (storeTranscript g x.2)) := by
    simp only [zero, map_eq_bind_pure_comp, Function.comp_def, Pair.instanceDraw,
      LearningWithErrors.distr, binary, embeddedBatchProblem, bind_assoc, pure_bind]
    exact evalDist_bind_bind_swap _ _ _
  rw [score, probOutput_congr rfl he]
  simp only [Pair.instanceDraw, bind_assoc, pure_bind, Span.bind_E, expectation_pure]
  rw [PartialSearch.event]
  apply Span.mono_E
  intro s
  rw [PartialSearch.event]
  apply Span.mono_E
  intro A
  rw [PartialSearch.event]
  unfold expectation
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ support (ProbComp.sampleIID M χ)
  · exact mul_le_mul_of_nonneg_left (accept g p E S A s e fun i ↦ hχ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)) ENNReal.toReal_nonneg
  · simp [probOutput_eq_zero_of_not_mem_support he]

theorem volume (A : Mat) (s : Bits n) :
    Fintype.card {b : Vec // check g p E (A,b) s = true} ≤ (2*E+1)^M := by
  let Window := fun i ↦ {x : ZMod q //
    (LatticeCrypto.centeredRepr (x - linear g p A s i)).natAbs ≤ E}
  let F : {b : Vec // check g p E (A,b) s = true} → (∀ i, Window i) :=
    fun b i ↦ ⟨b.val i, (of_decide_eq_true b.property) i⟩
  have hi : Function.Injective F := by
    intro b c h
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  refine (Fintype.card_le_of_injective F hi).trans ?_
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (fun i _ ↦
    GSWQuadraticPreimageRowSupport.card_verification_window_le E (linear g p A s i))).trans ?_
  simp

omit [NeZero q] in
theorem point (X : Raw) :
    (Pr[= true | validate g p E S (storeTranscript g X)]).toReal ≤
      ∑ s : Bits n, if check g p E X s = true then (1:ℝ) else 0 := by
  rw [← RandomCheck.indicator, validate, expectation_map, readView_storeTranscript]
  unfold expectation
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases h : check g p E X s = true
  · simp only [h, ite_true, mul_one]
    rw [ ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  · simp [h]

theorem window (A : Mat) (s : Bits n) :
    (∑ b : Vec, if check g p E (A,b) s = true then (1:ℝ) else 0) ≤ (2*(E:ℝ)+1)^M := by
  have h := volume g p E A s
  rw [Fintype.card_subtype] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

theorem false_positive :
    (Pr[= true | ideal g n p >>= validate g p E S]).toReal ≤
      2^n * (2*(E:ℝ)+1)^M / (q:ℝ)^M := by
  have he : evalDist (ideal g n p >>= validate g p E S) =
      evalDist (do
        let A ← $ᵗ Mat
        let b ← $ᵗ (Vec)
        validate g p E S (storeTranscript g (A,b))) := by
    simp only [ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
    simp only [bind_assoc, pure_bind]
  rw [probOutput_congr rfl he, average]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.sum_le_sum fun b _ ↦ point g p E S (A,b)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ ↦ window g p E A s).trans ?_
  simp [Bits]

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation

variable {X : Type} {T : Signals X} {w b : ℕ}

theorem residue (hq : q = 2^w) {F : X → Raw} (hf : BatchSize T w F 0)
    {s : X → Fin n → Bool} (hs : ∀ i, Builds T {fun x ↦ s x i} b) (j : Fin M) :
    Has T w (fun x ↦ (F x).2 j - linear g p (F x).1 (s x) j)
      (residueCost n w b) := by
  have hv (i : Fin n) : Has T w (fun x ↦
      binaryEmbed (s x) i * (F x).1 i j) (w*(b+0+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    exact select (hs i) (hf.mask i j)
  have ha := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ha
  simp only [sub_eq_add_neg]
  exact (plus hq (hf.body j) (negate hq ha)).budget
    (by unfold residueCost; omega)

theorem deterministic (hq : q = 2^w) (E : ℕ) {s : StoredView g n p → Fin n → Bool}
    (hs : ∀ i, Builds (stored g p n w) {fun x ↦ s x i} b) :
    Builds (stored g p n w)
      {fun x ↦ check g p E (readView g (maskingView g x)) (s x)}
      (checkCost n M w b) := by
  let F := fun x : StoredView g n p ↦ readView g (maskingView g x)
  have hf : BatchSize (stored g p n w) w F 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
    · intro j
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(none,j,u),rfl⟩,rfl⟩
  have h := every (fun j x ↦ (LatticeCrypto.centeredRepr
    ((F x).2 j - linear g p (F x).1 (s x) j)).natAbs ≤ E)
    (fun j ↦ interval hq (residue g p hq hf hs j) E)
  rw [Fintype.card_fin] at h
  convert h using 1
  congr 1
  funext x
  unfold check
  exact decide_eq_decide.mpr Iff.rfl
  rfl


open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def observer (f : ∀ k, Guess k) (k : ℕ) : ViewObserver k :=
  validate (native k) (publicSamples k) (wideRadius k) (fun x ↦ pure (f k x))

noncomputable def chance (k : ℕ) (f : Guess k) :=
  score (fresh k) (native k) (publicSamples k) (fun x ↦ pure (f x))

theorem secure (hl : Hard dimension) (B : Polynomial ℕ) (f : ∀ k, Guess k)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (B.eval k)) :
    negligible (fun k ↦ ENNReal.ofReal (chance k (f k))) := by
  have ho : Small (observer f) (checkPoly B) := by
    intro k
    rw [check_eval]
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ x ↦ check (native k) (publicSamples k)
      (wideRadius k) (readView (native k) (maskingView (native k) x)) (f k x),
      fun _ ↦ zero_le_one,by simp,fun _ ↦ ?_,?_⟩
    · exact deterministic (native k) (publicSamples k)
        (show modulus k = 2^width k by unfold modulus; rfl) (wideRadius k) (hf k)
    · intro x
      simp [observer,validate]
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (observer f k))
      (zero_native _ hl ho)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hw
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  apply ENNReal.ofReal_le_ofReal
  rw [← zero_advantage]
  refine (real_le (fresh k) (native k) (publicSamples k) (wideRadius k)
    (fun x ↦ pure (f k x)) (fresh_bound k)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl ((false_positive (native k) (publicSamples k)
    (wideRadius k) (fun x ↦ pure (f k x))).trans (margin k hk)))
  unfold ProbComp.boolDistAdvantage
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Plain
