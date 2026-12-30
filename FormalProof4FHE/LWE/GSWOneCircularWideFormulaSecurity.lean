import FormalProof4FHE.LWE.GSWOneCircularFormulaStateBound
import FormalProof4FHE.LWE.GSWOneCircularTightGateSecurity

/-! # Full-key security for growing formula alphabets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WideFormula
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
open FormulaGame (payoff)
open ExpansionLoss (probes)
open FormulaState (charge)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "M" => count k
local notation "Tr" => Shape (dimension k) (count k) (width k)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))
local notation "P" => publicSamples k
local notation "offer" => ViewObserver k
local notation "R" => ZMod (modulus k)

/-! ## A uniform estimate for all allowed state spaces -/

def steps (r e : ℕ) := 2*stride r*e

noncomputable def risk (r e C : ℕ) := (2:ℝ)^charge r (steps r e) C k *
  rate M W (probes k) r (k+1) (steps r e) 0

theorem negligible_risk (r e C : ℕ) :
    negligible fun i ↦ ENNReal.ofReal (risk i r e C) :=
  FormulaState.negligible_scaled r (steps r e) C

/-- The alphabet, the tree and the node computations can all vary with
the security parameter. Only the upper bounds are common. -/
def Branch (r e C : ℕ) (F : Fn) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (A : Tr),
    Fintype.card α ≤ 2^(C*(k+1)^3) ∧ MaskFormula.weight A ≤ (k+1)^e ∧
      Sparse r ((k+1)*probes k) A ∧ Tests α A F

theorem rows : (k+1)*probes k ≤ N ∧ probes k + k ≤ N := by
  rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula,probes]
  have ha : k+1 ≤ (k+1)^5 := le_self_pow₀ (Nat.succ_pos k) (by decide : (5:ℕ) ≠ 0)
  have hb : (k+1)^4 ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [← pow_succ',show 4+1 = 5 from rfl]
  omega

theorem Branch.bound {r e C : ℕ} {F : Fn} (h : Branch k r e C F)
    (hr : 1 ≤ r) (hk : Ready k r) (z : Shift) :
    deviation z F ≤ risk k r e C := by
  obtain ⟨α,_,_,A,hc,hw,hs,hf⟩ := h
  have hn : probes k+r ≤ N := (Nat.add_le_add_left hk.1 _).trans (rows k).2
  exact FormulaState.polynomial (α := α) (w := W) (q := modulus k)
    (x := k+1) (d := probes k) (r := r) (e := e) (b := C*(k+1)^3) (A := A) (F := F)
    (by unfold modulus; rfl) z hs hr hk.2 hn le_rfl hw hc hf

theorem of_reads {α : Type} [Fintype α] [Nontrivial α] {r C : ℕ} {A : Tr}
    (hc : Fintype.card α ≤ 2^(C*(k+1)^3)) (hr : Reads r A) (hk : 33*r ≤ k+1)
    {F : Fn} (hf : Tests α A F) : Branch k r 20 C F :=
  ⟨α,inferInstance,inferInstance,A,hc,(FormulaDecay.eligible_of_reads k hr hk).2,
    sparse hr (rows k).1,hf⟩

/-! ## Private coins and arbitrary state updates -/

def Mixed (T : (Fn) → Prop) (D : offer) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (F : I → Fn),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, T (F i)) ∧
      ∀ X, payoff k D X = ∑ i, p i * F i X

theorem Mixed.map {T U : (Fn) → Prop} {D : offer} (h : Mixed k T D)
    (hu : ∀ F, T F → U F) : Mixed k U D := by
  obtain ⟨I,t,p,F,hp,ht,hf,he⟩ := h
  exact ⟨I,t,p,F,hp,ht,fun i ↦ hu _ (hf i),he⟩

theorem deterministic {T : (Fn) → Prop} {D : offer}
    (h : T (payoff k D)) : Mixed k T D :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ payoff k D,fun _ ↦ zero_le_one,
    by simp,fun _ ↦ h,fun _ ↦ by simp⟩

theorem Mixed.bound {T : (Fn) → Prop} {D : offer} (h : Mixed k T D)
    (z : Shift) {ε : ℝ} (hu : ∀ F, T F → deviation z F ≤ ε) :
    deviation z (payoff k D) ≤ ε := by
  obtain ⟨I,t,p,F,hp,ht,hf,he⟩ := h
  refine (FormulaGame.mix k hp he z).trans ?_
  refine (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
    (hu (F i) (hf i)) (hp i))).trans_eq ?_
  rw [← sum_mul,ht,one_mul]

theorem finite {r e C : ℕ} (hr : 1 ≤ r) (hk : Ready k r) {D : offer}
    (hd : Mixed k (Branch k r e C) D) (χ : ProbComp R) :
    advantage (native k) N P χ D ≤ risk k r e C + risk k r e C :=
  FormulaGame.game k χ D fun z ↦ hd.bound k z fun _ hf ↦ hf.bound k hr hk z

theorem secure {r e C : ℕ} (hr : 1 ≤ r) (D : Observers)
    (hd : ∀ᶠ i in atTop, Mixed i (Branch i r e C) (D i))
    (χ : DigitSlice.Noises) : Secure χ D := by
  have h := negligible_risk r e C
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h h)
  filter_upwards [eventually_ready r,hd] with i hi hh
  exact ENNReal.ofReal_le_ofReal (finite i hr hi hh (χ i))

theorem family : Operational.Reusable fresh ∧
    ∀ (r e C : ℕ), 1 ≤ r → ∀ D : Observers,
      (∀ᶠ i in atTop, Mixed i (Branch i r e C) (D i)) → Secure fresh D :=
  ⟨Operational.native_correct,fun _ _ _ hr D h ↦ secure hr D h fresh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WideFormula
