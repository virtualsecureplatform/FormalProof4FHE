import FormalProof4FHE.LWE.GSWOneCircularFormulaDecayBound

/-! # Full fresh GSW key security for randomized formulas of arbitrary depth -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaGame
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Finset
open MaskWave WaveEnergy MaskFormula FormulaTest FormulaEstimate
open FormulaDecay (Test Ready eventually_ready loss negligible_loss)
open NativePublic (run)
open NativeParity (offset offset_run)
open DigitSlice (Observers Secure)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "P" => publicSamples k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "target" => stamp (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "R" => ZMod (modulus k)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))
local notation "Tr" => Shape (dimension k) (count k) (width k)

/-! ## A stored-key comparison for arbitrary response offsets -/

noncomputable def payoff (D : offer) : Fn :=
  fun X ↦ Pr[= true | D (save X)].toReal

theorem branch (χ : ProbComp R) (Z : Ks → Obs) (D : offer) (s : Ks) :
    run χ s (Z s) (rawTest D) =
      expectation (ProbComp.sampleIID M χ) fun e ↦
        𝔼 A, payoff k D (emit (fun v ↦ e + offset v (Z v)) s A) := by
  rw [offset_run,HelperEntropy.exchange]
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine expect_congr rfl fun A _ ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  simp only [liftObserver,payoff,emit,Prod.mk_add_mk,add_zero,add_assoc]

theorem close (χ : ProbComp R) (Z : Ks → Obs) (D : offer) {b : ℝ}
    (h : ∀ z, deviation z (payoff k D) ≤ b) :
    |(𝔼 s, run χ s (Z s) (rawTest D)) - 𝔼 X, payoff k D X| ≤ b := by
  let μ := ProbComp.sampleIID M χ
  simp only [branch k χ Z D,← HelperEntropy.exchange]
  rw [← expectation_const μ (𝔼 X, payoff k D X)]
  refine NativeBias.iid_average _ _ _ fun e _ ↦ ?_
  rw [← expect_const (univ_nonempty (α := Ks)) (𝔼 X, payoff k D X),← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (h (fun s ↦ e + offset s (Z s)))

theorem game (χ : ProbComp R) (D : offer) {b : ℝ} (h : ∀ z, deviation z (payoff k D) ≤ b) :
    advantage (native k) N P χ D ≤ b + b := by
  change |score (GSWOneCircular.real (native k) N P χ) D -
    score (GSWOneCircular.zero (native k) N P χ) D| ≤ _
  rw [Tangent.Clique.Direct.Complement.real_score,Tangent.Clique.Direct.Complement.zero_score]
  refine (abs_sub_le _ (𝔼 X, payoff k D X) _).trans (add_le_add ?_ ?_)
  · exact close k χ target D h
  rw [abs_sub_comm]
  simpa only [run,add_zero] using close k χ (fun _ ↦ 0) D h

/-! ## Randomized formula observers -/

/-- A finite mixture of deterministic tests, in the same acceptance
probability convention as the circuit size model. -/
def Randomized (α : Type) (r e : ℕ) (D : offer) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (F : I → Fn),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Test k α r e (F i)) ∧
      ∀ X, payoff k D X = ∑ i, p i * F i X

theorem deterministic {α : Type} {r e : ℕ} {D : offer} (h : Test k α r e (payoff k D)) :
    Randomized k α r e D :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ payoff k D,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ h,fun _ ↦ by simp⟩

theorem mix {I : Type} [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {F : I → Fn} {G : Fn} (hg : ∀ X, G X = ∑ i, p i * F i X) (z : Shift) :
    deviation z G ≤ ∑ i, p i * deviation z (F i) := by
  unfold deviation
  simp only [hg,WaveEnergy.expect_sum,← mul_expect,← sum_sub_distrib,← mul_sub]
  simp only [mul_expect,← WaveEnergy.expect_sum]
  refine expect_le_expect fun s _ ↦ ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i _ ↦ by rw [abs_mul,abs_of_nonneg (hp i)]

theorem uniform {α : Type} [Fintype α] [Nontrivial α] {r e : ℕ} (hr : 1 ≤ r)
    (hk : Ready k r) {D : offer} (hd : Randomized k α r e D) (z : Shift) :
    deviation z (payoff k D) ≤ loss k r e (Fintype.card α) := by
  obtain ⟨I,_,p,F,hp,hs,hf,he⟩ := hd
  refine (mix k hp he z).trans ?_
  refine (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
    (FormulaDecay.bound k hr hk (hf i) z) (hp i))).trans_eq ?_
  rw [← sum_mul,hs,one_mul]

theorem finite {α : Type} [Fintype α] [Nontrivial α] {r e : ℕ} (hr : 1 ≤ r)
    (hk : Ready k r) {D : offer} (hd : Randomized k α r e D) (χ : ProbComp R) :
    advantage (native k) N P χ D ≤
      loss k r e (Fintype.card α) + loss k r e (Fintype.card α) :=
  game k χ D (uniform k hr hk hd)

/-! ## A reusable key and bounded mask reads at arbitrary depth -/

/-- Each deterministic branch has its own tree. There is no restriction
on response access, tree height or which mask bits occur. -/
def ReadBounded (α : Type) (r : ℕ) (D : offer) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (F : I → Fn),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, ∃ A : Tr, Reads r A ∧ Tests α A (F i)) ∧
    ∀ X, payoff k D X = ∑ i, p i * F i X

theorem of_reads {α : Type} {r : ℕ} {D : offer} (hd : ReadBounded k α r D)
    (hk : 33*(r+1) ≤ k+1) : Randomized k α (r+1) 20 D := by
  obtain ⟨I,_,p,F,hp,hs,hf,he⟩ := hd
  refine ⟨I,inferInstance,p,F,hp,hs,?_,he⟩
  intro i
  obtain ⟨A,hA,ht⟩ := hf i
  exact FormulaDecay.reads k (fun x ↦ (hA x).trans (Nat.le_succ _)) ht hk

theorem secure {α : Type} [Fintype α] [Nontrivial α] {r e : ℕ} (hr : 1 ≤ r)
    (D : Observers) (hd : ∀ᶠ i in atTop, Randomized i α r e (D i)) (χ : DigitSlice.Noises) :
    Secure χ D := by
  have h := negligible_loss r e (Fintype.card α)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h h)
  filter_upwards [eventually_ready r,hd] with i hi hh
  exact ENNReal.ofReal_le_ofReal (finite i hr hi hh (χ i))

theorem read_secure {α : Type} [Fintype α] [Nontrivial α] {r : ℕ}
    (D : Observers) (hd : ∀ᶠ i in atTop, ReadBounded i α r (D i)) (χ : DigitSlice.Noises) :
    Secure χ D := by
  refine secure (α := α) (e := 20) (r := r+1) (by omega) D ?_ χ
  filter_upwards [hd,eventually_ge_atTop (33*(r+1))] with i hi hh
  exact of_reads i hi (hh.trans (Nat.le_succ _))

/-- The existing fresh key supports arbitrary evaluation depth. The
observer is a randomized formula with a fixed bound on occurrences
of each mask bit. Every node also has all response bits. -/
theorem family : Operational.Reusable fresh ∧
    ∀ (α : Type) [Fintype α] [Nontrivial α] (r : ℕ) (D : Observers),
      (∀ᶠ i in atTop, ReadBounded i α r (D i)) → Secure fresh D :=
  ⟨Operational.native_correct,fun _ _ _ _ D h ↦ read_secure D h fresh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaGame
