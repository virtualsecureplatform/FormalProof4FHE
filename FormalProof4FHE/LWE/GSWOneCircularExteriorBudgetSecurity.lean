import FormalProof4FHE.LWE.GSWOneCircularExteriorGateSignalsBound

/-! # Linear total size with an arbitrary circuit on exterior mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExteriorBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaEstimate
open FormulaDecay (Ready eventually_ready)
open DigitSlice (Observers Secure)
open OnePass GateExpansion
open ConcreteBudget (keyBits)
open WideFormula (Mixed)
open WireFormula (wire mask value)
open AdaptiveFormula (remaining price)
open AdaptiveFormula (expense memory)
open ExteriorGate (side exterior)

section

variable (k : ℕ) {a l : ℕ}
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "Used" => Finset (StoredParity.Circuit.View k → Bool)
local notation "Part" => Fin a ⊕ Fin l ≃ Fin (dimension k)
local notation "SetS" => Signals (StoredParity.Circuit.View k)
local notation "P" => publicSamples k
local notation "offer" => ViewObserver k
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "R" => ZMod (modulus k)

/-! ## Applying a surplus gate bound only to the second circuit -/

theorem leaf_error {t : ℕ} (e : Part) (ha : remaining k t ≤ a) (hk : Ready k 1)
    (hh : 33 ≤ k+1) (z : Shift) {T : SetS} (hs : T ⊆ side k e)
    {V : Used} (hv : (↑V : SetS) ⊆ T ∪ S) {u} (hu : Once V u) :
    deviation z (value k (fun v ↦ u (inputs v))) ≤ price k 1 t 1 := by
  have hn : a+l = N := by simpa using Fintype.card_congr e
  refine WaveSection.fixed e _ z fun B y ↦ ?_
  obtain ⟨A,hA,hf⟩ := ExteriorGate.leaf k B hs hv hu
  have hc : Fintype.card Bool ≤ 2^memory k t 1 := by
    rw [Fintype.card_bool]
    exact le_self_pow₀ (by decide) (by unfold memory; positivity)
  exact AdaptiveFormula.terminal k ⟨ha,by omega,Bool,inferInstance,inferInstance,
    A,hc,hA,hf⟩ (le_refl 1) hk (by omega) y

theorem nonneg_price (t C : ℕ) : 0 ≤ price k 1 t C :=
  mul_nonneg (by positivity) (FormulaEstimate.nonneg _ _ _ _ _ _ _)

theorem pay (t C : ℕ) :
    2^expense k 1 t C * price k 1 t 1 = price k 1 t (C+1) := by
  unfold price
  rw [← mul_assoc,← pow_add]
  have he : expense k 1 t C + expense k 1 t 1 = expense k 1 t (C+1) := by
    unfold expense memory
    ring
  rw [he]

theorem bound {t C g u s : ℕ} (e : Part) (ha : remaining k t ≤ a)
    (hk : Ready k 1) (hh : 33 ≤ k+1) {T : SetS} {f : Sig}
    (h₁ : Builds (exterior k e) T g) (h₂ : Builds (T ∪ S) {f} u)
    (hs : Needs (T ∪ S) f s) (hb : u+1 ≤ s + expense k 1 t C) (z : Shift) :
    deviation z (value k f) ≤ price k 1 t (C+1) := by
  rw [← pay]
  exact GateExpansion.estimate h₂ hs hb (fun a ↦ deviation z (value k a))
    (nonneg_price k t 1) (fun _ hv _ ht ↦
      leaf_error k e ha hk hh z (ExteriorGate.side_outputs k e h₁) hv ht)
    (WireFormula.additive k z)

/-! ## Gate budgets for randomized two-stage circuits -/

/-- The first circuit may share gates without restriction on the exterior
mask rows and all responses. The second receives its outputs and every
original wire. Only the second has a constraint on excess gates. -/
def Circuit (t C b : ℕ) (f : Sig) : Prop :=
  ∃ (a l : ℕ) (e : Fin a ⊕ Fin l ≃ Fin N) (T : SetS) (g u s : ℕ),
    remaining k t ≤ a ∧ Builds (exterior k e) T g ∧ Builds (T ∪ S) {f} u ∧
      Needs (T ∪ S) f s ∧ u+1 ≤ s + expense k 1 t C ∧ g+u ≤ b

def Observer (t C b : ℕ) (D : offer) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Sig),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Circuit k t C b (f i)) ∧
    ∀ v, Sketch.accept (D v) = ∑ i, p i * Sketch.accept (pure (f i v))

theorem Circuit.size {t C b : ℕ} {f : Sig} (h : Circuit k t C b f) : Builds S {f} b := by
  obtain ⟨_,_,e,_,_,_,_,_,h₁,h₂,_,_,hb⟩ := h
  exact (ExteriorGate.compose k e h₁ h₂).budget hb

theorem Observer.size {t C b : ℕ} {D : offer} (h : Observer k t C b D) :
    Mixture S D b := by
  obtain ⟨I,i,p,f,hp,ht,hf,he⟩ := h
  exact ⟨I,i,p,f,hp,ht,fun j ↦ (hf j).size k,he⟩

theorem Observer.mixed {t C b : ℕ} {D : offer} (h : Observer k t C b D) :
    Mixed k (fun F ↦ ∃ f, Circuit k t C b f ∧ F = value k f) D := by
  obtain ⟨I,i,p,f,hp,ht,hf,he⟩ := h
  refine ⟨I,i,p,fun j ↦ value k (f j),hp,ht,fun j ↦ ⟨_,hf j,rfl⟩,?_⟩
  intro X
  change Sketch.accept (D (save X)) = _
  rw [he]
  refine sum_congr rfl fun j _ ↦ ?_
  cases hh : f j (save X) <;> simp [Sketch.accept,value,hh]

theorem finite {t C b : ℕ} {D : offer} (h : Observer k t C b D)
    (hk : Ready k 1) (hh : 33 ≤ k+1) (χ : ProbComp R) :
    advantage (native k) N P χ D ≤ price k 1 t (C+1) + price k 1 t (C+1) := by
  apply FormulaGame.game
  intro z
  apply (h.mixed k).bound k z
  rintro _ ⟨f,⟨_,_,e,_,_,_,_,ha,h₁,h₂,hs,hb,_⟩,rfl⟩
  exact bound k e ha hk hh h₁ h₂ hs hb z

theorem secure {t C : ℕ} (b : ℕ → ℕ) (D : Observers)
    (h : ∀ᶠ i in atTop, Observer i t C (b i) (D i))
    (χ : DigitSlice.Noises) : Secure χ D := by
  have hp := AdaptiveFormula.decay 1 t (C+1)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hp hp)
  filter_upwards [h,eventually_ready 1,eventually_ge_atTop 33] with i hi hk hh
  exact ENNReal.ofReal_le_ofReal (finite i hi hk (hh.trans (Nat.le_succ _)) (χ i))

/-- Any fixed multiple of the key length is permitted in the total budget.
The excess gate condition in Circuit still applies to the second stage. -/
theorem family : Operational.Reusable fresh ∧
    ∀ (t C c : ℕ) (D : Observers),
      (∀ᶠ i in atTop, Observer i t C (c*keyBits i) (D i)) →
        KeyLinear.Linear D ∧ Secure fresh D := by
  refine ⟨Operational.native_correct,?_⟩
  intro t C c D h
  exact ⟨(KeyLinear.linear_iff D).mpr ⟨c,h.mono fun i hi ↦ hi.size i⟩,
    secure (fun i ↦ c*keyBits i) D h fresh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ExteriorBudget
