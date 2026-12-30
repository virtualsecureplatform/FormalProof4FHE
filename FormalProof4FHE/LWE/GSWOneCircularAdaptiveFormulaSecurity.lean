import FormalProof4FHE.LWE.GSWOneCircularWaveSectionComparison

/-! # Adaptive exterior reads and unrestricted prior computation on most of the key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveFormula
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaEstimate
open FormulaTest (Tests)
open FormulaDecay (Ready eventually_ready)
open DigitSlice (Observers Secure)
open OnePass GateExpansion
open WaveSection (Adaptive)
open WideFormula (Mixed steps)

section

variable (k : ℕ) {a l : ℕ}
local notation "N" => dimension k
local notation "W" => width k
local notation "M" => count k
local notation "LocalTree" => Shape a (count k) (width k)
local notation "P" => publicSamples k
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "R" => ZMod (modulus k)
local notation "LocalFn" => BatchTranscript (ZMod (modulus k)) a (count k) → ℝ

/-! ## A tradeoff between exterior access and state bits -/

def samples (t : ℕ) := 2*(k+1)^(t+1)
def remaining (t : ℕ) := 2*(k+1)^(t+2)
def memory (t C : ℕ) := C*(k+1)^t

def expense (r t C : ℕ) :=
  memory k t C * (4 * Nat.log 2 (k+1) * r) * steps r 20

noncomputable def price (r t C : ℕ) :=
  (2:ℝ)^expense k r t C * rate M W (samples k t) r (k+1) (steps r 20) 0

theorem row_count (t : ℕ) : (k+1)*samples k t = remaining k t := by
  unfold samples remaining
  rw [pow_succ _ (t+1)]
  ring

theorem fits (t : ℕ) (ht : t ≤ 3) : remaining k t ≤ N := by
  unfold remaining
  rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem cover (t r : ℕ) (hr : r ≤ k) : samples k t + r ≤ remaining k t := by
  rw [← row_count,add_mul,one_mul,add_comm (k * _)]
  exact Nat.add_le_add_left (hr.trans (Nat.le_mul_of_pos_right _ (by
    unfold samples
    positivity))) _

theorem decay (r t C : ℕ) : negligible fun i ↦ ENNReal.ofReal (price i r t C) := by
  apply ExpansionLoss.scaled
  let u := steps r 20
  let c := 2^(u+1)*C*4*r*u
  filter_upwards [FormulaState.log_budget c] with i hi
  have hu : i ≤ (i+1)^(t+1) :=
    (Nat.le_succ i).trans (le_self_pow₀ (Nat.succ_pos _) (by omega : t+1 ≠ 0))
  calc
    _ = c*Nat.log 2 (i+1)*(i+1)^t+i := by unfold expense memory c u; ring
    _ ≤ (i+1)*(i+1)^t+(i+1)^(t+1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))) hu
    _ = _ := by unfold samples; ring

theorem small {r : ℕ} (hk : 33*r ≤ k+1) (ha : a ≤ N)
    {A : LocalTree} (h : Reads r A) : MaskFormula.weight A ≤ (k+1)^20 := by
  have hc : a*M*W ≤ ConcreteBudget.keyBits k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ha.trans (Nat.le_succ _)))
  refine h.bound.trans ((Nat.mul_le_mul_right _ (hc.trans (KeyLinear.upper k))).trans ?_)
  rw [pow_succ (k+1) 19]
  calc
    33*(k+1)^19*r = (k+1)^19*(33*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hk

/-! ## Adaptive unrestricted preprocessing before the terminal formula -/

/-- All information in the previously inspected rows can be used for free
in choosing the tree and all its operations. -/
def Terminal (r t C j : ℕ) (F : BatchTranscript R j M → ℝ) : Prop :=
  remaining k t ≤ j ∧ j ≤ N ∧
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (A : Shape j M W),
      Fintype.card α ≤ 2^memory k t C ∧ Reads r A ∧ Tests α A F

def ObserverAt (r t C : ℕ) := Mixed k (Adaptive (Terminal k r t C))

theorem terminal {r t C : ℕ} {F : LocalFn} (h : Terminal k r t C a F)
    (hr : 1 ≤ r) (hk : Ready k r) (hh : 33*r ≤ k+1) (z : Bits a → Body) :
    deviation z F ≤ price k r t C := by
  obtain ⟨ha,ho,α,_,_,A,hc,hf,ht⟩ := h
  have hn := (cover k t r hk.1).trans ha
  have hs := sparse hf ha
  have hw := small k hh ho hf
  exact FormulaState.polynomial (α := α) (w := W) (q := modulus k)
    (x := k+1) (d := samples k t) (r := r) (e := 20) (b := memory k t C) (A := A) (F := F)
    (by unfold modulus; rfl) z hs hr hk.2 hn (row_count k t).le hw hc ht

theorem finite {r t C : ℕ} (hr : 1 ≤ r) (hk : Ready k r) (hh : 33*r ≤ k+1)
    {D : offer} (hd : ObserverAt k r t C D) (χ : ProbComp R) :
    advantage (native k) N P χ D ≤ price k r t C + price k r t C := by
  apply FormulaGame.game
  intro z
  refine WideFormula.Mixed.bound k hd z fun F hf ↦ ?_
  exact hf.bound (fun _ _ h ↦ terminal k h hr hk hh) z

theorem secure {r t C : ℕ} (hr : 1 ≤ r) (D : Observers)
    (hd : ∀ᶠ i in atTop, ObserverAt i r t C (D i)) (χ : DigitSlice.Noises) : Secure χ D := by
  have h := decay r t C
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h h)
  filter_upwards [eventually_ready r,eventually_ge_atTop (33*r),hd] with i hi hu hh
  exact ENNReal.ofReal_le_ofReal (finite i hr hi (hu.trans (Nat.le_succ _)) hh (χ i))

/-- The state parameter t ranges from 0 to 3 at the existing dimension.
At t = 0 the remaining fraction of rows can be as small as 1/(k+1)³. -/
theorem family : Operational.Reusable fresh ∧
    ∀ (r t C : ℕ), 1 ≤ r → ∀ D : Observers,
      (∀ᶠ i in atTop, ObserverAt i r t C (D i)) → Secure fresh D :=
  ⟨Operational.native_correct,fun _ _ _ hr D h ↦ secure hr D h fresh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveFormula
