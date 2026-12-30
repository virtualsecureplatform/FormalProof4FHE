import FormalProof4FHE.LWE.GSWOneCircularExpansionLossBound

/-! # Linear-size security near the minimum gate count for the input support -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TightGate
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
open FormulaGame (payoff)
open ConcreteBudget (keyBits)
open ExpansionLoss (Allowed reads_one error error_nonneg negligible_error)
open WireFormula (wire value)

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))
local notation "ViewK" => StoredParity.Circuit.View k
local notation "Sig" => StoredParity.Circuit.View k → Bool
local notation "Used" => Finset (StoredParity.Circuit.View k → Bool)
local notation "N" => dimension k
local notation "P" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := P)
local notation "R" => ZMod (modulus k)

/-! ## Circuit cost versus distinct determining inputs -/

/-- In each deterministic branch the gate budget exceeds the minimum
tree size dictated by the input support by at most b. -/
def Tight (b : ℕ) (f : Sig) : Prop :=
  ∃ g s, Builds S {f} g ∧ Needs S f s ∧ g+1 ≤ s+b

/-- The same mixture convention as the unrestricted circuit model. -/
def Randomized (b : ℕ) (D : offer) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Sig),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Tight k b (f i)) ∧
    ∀ v, Sketch.accept (D v) = ∑ i, p i * Sketch.accept (pure (f i v))

theorem needs_le {s g : ℕ} {f : Sig} (hg : Builds S {f} g) (hs : Needs S f s) : s ≤ keyBits k := by
  let V : Used := univ.image (wire k)
  have he : (↑V : Signals ViewK) = S := by simp [V,WireFormula.wires_eq]
  have ht : Determines V f := by
    intro x y h
    obtain ⟨U,hu,_,hh⟩ := GateExpansion.circuit hg
    rw [← he] at hu
    exact hh.agree (fun i hi ↦ h i (hu hi))
  have hc := hs V he.le ht
  exact hc.trans (card_image_le.trans_eq (by rw [card_univ,KeyLinear.count_bits]))

theorem Tight.size {b : ℕ} {f : Sig} (h : Tight k b f) :
    Builds S {f} (keyBits k + b) := by
  obtain ⟨g,s,hg,hs,hb⟩ := h
  have hh := needs_le k hg hs
  exact hg.budget (by omega)

theorem Randomized.size {b : ℕ} {D : offer} (h : Randomized k b D) :
    Mixture S D (keyBits k + b) := by
  obtain ⟨I,t,p,f,hp,ht,hf,he⟩ := h
  exact ⟨I,t,p,f,hp,ht,fun i ↦ (hf i).size k,he⟩

theorem Tight.bound (hk : Ready k 1) (hk' : 33 ≤ k+1) {b : ℕ} {f : Sig}
    (h : Tight k b f) (z : Shift) :
    deviation z (value k f) ≤ 2^b*error k := by
  obtain ⟨g,s,hg,hs,hb⟩ := h
  exact WireFormula.reduction k hg hs hb z (error_nonneg k) (reads_one k hk hk' z)

/-! ## Random coins and the existing real versus zero experiment -/

theorem deterministic {b : ℕ} {f : Sig} (hf : Tight k b f) :
    Randomized k b (fun x ↦ pure (f x)) :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ hf,fun _ ↦ by simp⟩

theorem Randomized.bound (hk : Ready k 1) (hk' : 33 ≤ k+1) {b : ℕ} {D : offer}
    (h : Randomized k b D) (z : Shift) :
    deviation z (payoff k D) ≤ 2^b*error k := by
  obtain ⟨I,t,p,f,hp,ht,hf,he⟩ := h
  have hx (i : I) (X : Obs) : Sketch.accept (pure (f i (save X))) = value k (f i) X := by
    cases hh : f i (save X) <;> simp [Sketch.accept,value,hh]
  have hy (X : Obs) : payoff k D X = ∑ i, p i * value k (f i) X := by
    change Sketch.accept (D (save X)) = _
    simp only [he,hx]
  refine (FormulaGame.mix k (F := fun i ↦ value k (f i)) hp hy z).trans ?_
  refine (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
    ((hf i).bound k hk hk' z) (hp i))).trans_eq ?_
  rw [← sum_mul,ht,one_mul]

theorem finite (hk : Ready k 1) (hk' : 33 ≤ k+1) {b : ℕ} {D : offer}
    (h : Randomized k b D) (χ : ProbComp R) :
    advantage (native k) N P χ D ≤ 2^b*error k + 2^b*error k :=
  FormulaGame.game k χ D (h.bound k hk hk')

theorem secure {b : ℕ → ℕ} (hb : Allowed b) (D : Observers)
    (h : ∀ᶠ i in atTop, Randomized i (b i) (D i)) (χ : DigitSlice.Noises) :
    Secure χ D := by
  have he := negligible_error b hb
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [h,eventually_ready 1,eventually_ge_atTop 33] with i hi hh ht
  exact ENNReal.ofReal_le_ofReal (finite i hh (ht.trans (Nat.le_succ _)) hi (χ i))

/-! ## A full-support case of linear-size circuit security -/

theorem linear {b : ℕ → ℕ} (hb : Allowed b) (D : Observers)
    (h : ∀ᶠ i in atTop, Randomized i (b i) (D i)) : KeyLinear.Linear D := by
  refine (KeyLinear.linear_iff D).mpr ⟨2,?_⟩
  filter_upwards [hb,h] with i hi hd
  have hu : b i ≤ (i+1)^4 := le_trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(ExpansionLoss.rounds+1)))
    ((Nat.le_add_right _ i).trans hi)
  have hv := Nat.pow_le_pow_right (show 0 < i+1 from Nat.succ_pos i)
    (show 4 ≤ 19 by decide)
  have hw := (KeyLinear.lower i).trans (KeyLinear.compare i).1
  obtain ⟨I,t,p,f,hp,ht,hf,he⟩ := hd.size i
  exact ⟨I,t,p,f,hp,ht,fun j ↦ (hf j).budget (by omega),he⟩

theorem within {a : ℕ} {f : Sig} (hg : Builds S {f} (keyBits k + a*(k+1)^3))
    (hs : Needs S f (keyBits k - a*(k+1)^3)) :
    Tight k ((2*a+1)*(k+1)^3) f := by
  refine ⟨_,_,hg,hs,?_⟩
  have h : 1 ≤ (k+1)^3 := Nat.one_le_pow _ _ (by omega)
  rw [add_mul,one_mul,mul_assoc]
  omega

/-- Shared gates are allowed. A circuit can depend on every input and
have a cubic surplus above the key length. The dependence assumption
is a separate restriction on the observer. -/
theorem full_support (a : ℕ) (f : ∀ i, StoredParity.Circuit.View i → Bool)
    (h : ∀ᶠ i in atTop,
      Builds (wires i) {f i} (keyBits i + a*(i+1)^3) ∧
      Needs (wires i) (f i) (keyBits i - a*(i+1)^3)) :
    KeyLinear.Linear (fun i v ↦ pure (f i v)) ∧
      Secure fresh (fun i v ↦ pure (f i v)) := by
  have hd := h.mono fun i hi ↦ deterministic i (within i hi.1 hi.2)
  have hb := ExpansionLoss.cubic (2*a+1)
  exact ⟨linear hb _ hd,secure hb _ hd fresh⟩

theorem family : Operational.Reusable fresh ∧
    ∀ (b : ℕ → ℕ), Allowed b → ∀ D : Observers,
      (∀ᶠ i in atTop, Randomized i (b i) (D i)) →
        KeyLinear.Linear D ∧ Secure fresh D :=
  ⟨Operational.native_correct,fun _ hb D h ↦ ⟨linear hb D h,secure hb D h fresh⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.TightGate
