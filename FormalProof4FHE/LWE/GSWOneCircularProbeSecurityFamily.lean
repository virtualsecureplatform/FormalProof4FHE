import FormalProof4FHE.LWE.GSWOneCircularProbeCoverBound

/-! # Reusable GSW security for polynomial lists of local circuits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProbeSecurity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Finset
open MaskWave WaveEnergy
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open ConcreteBudget (keyBits)
open ProbeGates (output)
open BlockWave (Paid)
open IntervalBits (band)
open ProbeCover (Local loss price)
open DigitSlice (Observers Secure)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open FormulaDecay (charged rooted)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "P" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N P (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "D" => dimension (atRoot k)
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "zeroView" => GSWOneCircular.zero (native k) N P (fresh k)

/-! ## Random choices of local observers in the full stored challenge -/

/-- The circuits, probes and control blocks can all depend on the coins. -/
def Observer (b r : ℕ) (d : offer) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Sig),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, Builds S {f i} b ∧ Local k b r (output k (f i))) ∧
    ∀ v, Sketch.accept (d v) = ∑ i, p i * Sketch.accept (pure (f i v))

theorem Observer.size {b r : ℕ} {d : offer} (h : Observer k b r d) : Mixture S d b := by
  obtain ⟨I,i,p,f,hp,ht,hf,he⟩ := h
  exact ⟨I,i,p,f,hp,ht,fun j ↦ (hf j).1,he⟩

theorem branch {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {b r : ℕ} (hb : ProbeGates.cost k b ≤ p.eval k)
    {f : Sig} (hf : Builds S {f} b) (h : Local k b r (output k f)) :
    |score realView (fun x ↦ pure (f x)) - score zeroView (fun x ↦ pure (f x))| ≤
      loss k r δ + δ := by
  refine (abs_sub_le _ _ _).trans (add_le_add (ProbeCover.game k hp hδ hb hf h) ?_)
  obtain ⟨T,ht,_⟩ := h
  have hz : NativeBlock.shortfall k D T = 0 := ite_eq_right (not_lt.mpr ht)
  have hh : Mixture S (fun x ↦ pure (f x)) (p.eval k) :=
    ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,by simp,
      fun _ ↦ hf.budget (by unfold ProbeGates.cost at hb; omega),fun _ ↦ by simp⟩
  have hu := IntervalDepth.translated k (fresh k) p hp hδ _ hh (fun _ ↦ T)
    (fun _ _ _ ↦ rfl) 0 (fun _ _ _ ↦ rfl)
  rw [abs_sub_comm,IntervalDepth.zero_law]
  simpa only [hz,expect_const univ_nonempty,add_zero] using hu

theorem finite {p : Polynomial ℕ} {δ : ℝ} (hp : Paid k p δ) (hδ : 0 ≤ δ)
    {b r : ℕ} (hb : ProbeGates.cost k b ≤ p.eval k)
    {d : offer} (h : Observer k b r d) :
    advantage (native k) N P (fresh k) d ≤ loss k r δ + δ := by
  obtain ⟨I,i,c,f,hc,ht,hf,he⟩ := h
  let g := fun j v ↦ (pure (f j v) : ProbComp Bool)
  change |Sketch.score realView d - Sketch.score zeroView d| ≤ _
  rw [Sketch.linear realView d c g he,Sketch.linear zeroView d c g he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul (loss k r δ + δ),← ht,sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hc j)]
  exact mul_le_mul_of_nonneg_left (branch k hp hδ hb (hf j).1 (hf j).2) (hc j)

/-! ## Polynomially many choices and arbitrary fixed linear budgets -/

noncomputable def budget (p : Polynomial ℕ) :=
  2*(KeyLinear.envelope 1 + p)+1

theorem enough {b : ℕ} {p : Polynomial ℕ} (h : b ≤ p.eval k) :
    ProbeGates.cost k b ≤ (budget p).eval k := by
  simp only [ProbeGates.cost,budget,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  have hh := KeyLinear.enough k 1
  rw [one_mul] at hh
  omega

theorem decay (q : Polynomial ℕ) {δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ δ i)
    (hδ : negligible fun i ↦ ENNReal.ofReal (δ i)) :
    negligible fun i ↦ ENNReal.ofReal (loss i (q.eval i) (δ i) + δ i) := by
  have hp : negligible fun i ↦ ENNReal.ofReal (price i (δ i)) := by
    refine negligible_ofReal_add ?_ hδ
    simpa only [pow_zero,mul_one] using charged 0 _
      (rooted _ (fun _ ↦ by positivity) IntervalBits.decay)
  have h : ∀ i, 0 ≤ price i (δ i) + (1/2:ℝ)^band i := by
    intro i
    have := hn i
    unfold price
    positivity
  have he := scaled q (rooted _ h (negligible_ofReal_add hp IntervalBits.decay))
  unfold loss
  refine negligible_ofReal_add (negligible_ofReal_add ?_ hδ) hδ
  simpa only [pow_zero,mul_one] using charged 0 _ he

theorem secure (hl : Hard dimension) (p q : Polynomial ℕ) (f : Observers)
    (h : ∀ᶠ i in atTop, ∃ b r, b ≤ p.eval i ∧ r ≤ q.eval i ∧ Observer i b r (f i)) :
    Secure fresh f := by
  obtain ⟨δ,hδ,hp⟩ := NativeResize.pricing hl (queryPoly (budget p)) 1
  have hv : negligible fun i ↦ ENNReal.ofReal (max (δ i) 0) := by simpa using hδ
  refine negligible_of_eventuallyLE ?_ (decay q (fun _ ↦ le_max_right _ _) hv)
  filter_upwards [hp,h] with i hi hu
  obtain ⟨b,r,hb,hr,hf⟩ := hu
  rw [Polynomial.eval_one] at hi
  rw [max_eq_left hi.1]
  apply ENNReal.ofReal_le_ofReal
  refine (finite i hi.2 hi.1 (enough i hb) hf).trans ?_
  unfold loss
  gcongr

/-- The complete linear budget is available in each branch, including
all the public rows. The additional hypothesis is Local on that branch. -/
theorem family (hl : Hard dimension) : Operational.Reusable fresh ∧
    ∀ (c : ℕ) (q : Polynomial ℕ) (f : Observers),
    (∀ᶠ i in atTop, ∃ r, r ≤ q.eval i ∧ Observer i (c*keyBits i) r (f i)) →
    KeyLinear.Linear f ∧ Secure fresh f := by
  refine ⟨Operational.native_correct,?_⟩
  intro c q f h
  constructor
  · apply (KeyLinear.linear_iff f).mpr
    exact ⟨c,h.mono fun i hi ↦ hi.choose_spec.2.size i⟩
  refine secure hl (KeyLinear.envelope c) q f ?_
  filter_upwards [h] with i hi
  exact ⟨_,_,KeyLinear.enough i c,hi.choose_spec⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ProbeSecurity
