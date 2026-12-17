import FormalProof4FHE.LWE.GSWOneCircularStoredParityPlain

/-! # A uniform bound over fixed translations of the native zero batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction
open GSWSelfKey Prediction BoundedMoment
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode
variable {n b : ℕ}
open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
variable {q w : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "View" => StoredView g n p

omit [NeZero q] in
theorem translate (hq : q = 2^w) (f : View → Bool)
    (hf : Builds (stored g p n w) {f} b) (z : Raw) :
    Builds (stored g p n w) {fun x ↦ f (storeTranscript g (unpack g p x + z))}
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
  have hr := hf.subst G
  rw [show pull G {f} = {f ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Batch (k : ℕ) := BatchTranscript (ZMod (modulus k)) (dimension k) (count k)
abbrev Sample (k : ℕ) := Bits (dimension k) × Batch k

def source (k : ℕ) := Pair.instanceDraw (dimension k) (count k) (fresh k)

noncomputable def reward (k : ℕ) (f : Guess k) (x : Sample k) (z : Batch k) : ℝ :=
  if f (storeTranscript (native k) (x.2 + z)) = x.1 then 1 else 0

noncomputable def fixed (k : ℕ) (f : Guess k) (z : Batch k) :=
  expectation (source k) (fun x ↦ reward k f x z)

def shifted (k : ℕ) (f : Guess k) (z : Batch k) : Guess k :=
  fun x ↦ f (storeTranscript (native k) (unpack (native k) (publicSamples k) x + z))

theorem output {X : Type} [Fintype X] [DecidableEq X] (a b : X) :
    Pr[= a | (pure b : ProbComp X)].toReal = if b = a then 1 else 0 := by
  by_cases h : a = b
  · subst b; simp
  · simp [probOutput_pure,h,Ne.symm h]

theorem plain (k : ℕ) (f : Guess k) (z : Batch k) :
    fixed k f z = Plain.chance k (shifted k f z) := by
  unfold fixed Plain.chance Plain.score source
  apply congrArg (expectation _)
  funext x
  rw [output]
  unfold shifted unpack reward
  rw [readView_storeTranscript]

variable (f : ∀ k, Guess k) {P : Polynomial ℕ}

theorem uniform (hl : Hard dimension)
    (hf : ∀ k j, Builds (wires k) {fun x ↦ f k x j} (P.eval k)) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k z, fixed k (f k) z ≤ ε k := by
  have hm (k : ℕ) : ∃ z, ∀ u, fixed k (f k) u ≤ fixed k (f k) z := by
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (fixed k (f k)) Finset.univ_nonempty
    exact ⟨z,fun u ↦ hz u (Finset.mem_univ _)⟩
  choose z hz using hm
  refine ⟨fun k ↦ fixed k (f k) (z k),?_,hz⟩
  simp_rw [plain]
  refine Plain.secure hl (queryPoly P) (fun k ↦ shifted k (f k) (z k)) ?_
  intro k j
  rw [query_eval]
  exact (translate (native k) (publicSamples k) (show modulus k = 2^width k by
    unfold modulus; rfl) (fun x ↦ f k x j) (hf k j) (z k)).budget (Nat.le_succ _)

def actual (k : ℕ) (x : Sample k) : Batch k :=
  (0,signal (native k) (publicSamples k) x.1)

theorem diagonal (k : ℕ) :
    wins k (f k) = expectation (source k) (fun x ↦ reward k (f k) x (actual k x)) := by
  rw [wins,success,expectation_congr_evalDist
    (keygen_realView_evalDist (n := dimension k) (p := publicSamples k) (native k) (fresh k))]
  simp only [source,Pair.instanceDraw,fixedRealView,GSWBinaryRandomization.realView,
    bind_assoc,pure_bind,Span.bind_E,expectation_pure]
  simp only [output,reward,actual,signal,Prod.mk_add_mk,add_zero]
  simp_rw [add_right_comm (vecMul _ _) _ (GSWBinaryRandomization.signal _ _ _)]
  rfl

noncomputable def mass (k : ℕ) (μ : ProbComp (Batch k)) (x : Sample k) :=
  expectation μ (reward k (f k) x)

theorem average_mass (k : ℕ) (μ : ProbComp (Batch k)) {ε : ℝ}
    (h : ∀ z, fixed k (f k) z ≤ ε) :
    expectation (source k) (mass f k μ) ≤ ε := by
  have he : expectation (source k) (mass f k μ) = expectation μ (fixed k (f k)) := by
    unfold mass fixed expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
  rw [he, ← expectation_const μ ε]
  exact Span.mono_E μ h

noncomputable def rare (k : ℕ) (μ : ProbComp (Batch k)) (b : ℕ) :=
  expectation (source k) (fun x ↦ if (b:ℝ) * mass f k μ x < 1 then
    reward k (f k) x (actual k x) else 0)

theorem isolate (k : ℕ) (μ : ProbComp (Batch k)) (b : ℕ) {ε : ℝ}
    (h : ∀ z, fixed k (f k) z ≤ ε) :
    wins k (f k) ≤ rare f k μ b + (b:ℝ) * ε := by
  rw [diagonal]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (average_mass f k μ h) (Nat.cast_nonneg b)))
  rw [rare,← expectation_const_mul,← expectation_add]
  apply Span.mono_E
  intro x
  split
  · refine le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ?_)
    unfold mass expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by unfold reward; split <;> norm_num)
  · rename_i ht
    rw [zero_add]
    exact le_trans (by unfold reward; split <;> norm_num) (le_of_not_gt ht)

/-- The distribution and polynomial may depend on the circuit family. -/
def Coverage : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
    (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
    ∃ (μ : ∀ k, ProbComp (Batch k)) (Q : Polynomial ℕ),
      negligible (fun k ↦ ENNReal.ofReal (rare F k (μ k) (Q.eval k)))

theorem oneWay_of_coverage (hl : Hard dimension) (hc : Coverage) : OneWay := by
  intro B F hf
  obtain ⟨μ,Q,hr⟩ := hc B F hf
  obtain ⟨ε,he,hu⟩ := uniform F hl hf
  have hm : negligible (fun k ↦ ENNReal.ofReal (((Q.eval k : ℕ) : ℝ) * ε k)) := by
    simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact negligible_polynomial_mul he Q
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal
    (isolate F k (μ k) (Q.eval k) (hu k))) (negligible_ofReal_add hr hm)

theorem rare_le (k : ℕ) (μ : ProbComp (Batch k)) (b : ℕ) :
    rare f k μ b ≤ wins k (f k) := by
  rw [diagonal]
  apply Span.mono_E
  intro x
  split
  · exact le_rfl
  · unfold reward; split <;> norm_num

theorem circular_iff_coverage (hl : Hard dimension) : Circular ↔ Coverage := by
  rw [circular_iff_oneWay hl]
  refine ⟨?_,oneWay_of_coverage hl⟩
  intro hw B F hf
  refine ⟨fun _ ↦ pure 0,1,negligible_of_le ?_ (hw B F hf)⟩
  exact fun k ↦ ENNReal.ofReal_le_ofReal (rare_le F k _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction
