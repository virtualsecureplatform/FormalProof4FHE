import FormalProof4FHE.LWE.GSWOneCircularGate128Security
import FormalProof4FHE.LWE.GSWOneCircularOperationalSecurity

/-! # Linear-size circuits on the full fresh GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.KeyLinear
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open GSWStoredSecurityView
open ConcreteBudget (keyBits)
open DigitSlice (Observers Secure Noises)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "P" => publicSamples k

/-! ## Counting the public and control bits in the actual circuit encoding -/

/-- Bits in the controls alone. The actual observer also receives
the public rows under the same secret. -/
def controls := (N+1)*(N*((N+1)*W))*W

theorem split : keyBits k = controls k + (N+1)*P*W := by
  change (N+1)*(P+N*((N+1)*W))*W = _
  unfold controls
  ring

theorem count_bits : Fintype.card (Index N (count k) W) = keyBits k := by
  simp [Index,keyBits,mul_assoc]

theorem lower : 8*(k+1)^19 ≤ controls k := by
  refine le_trans (b := N*(N*(N*W))*W) (le_of_eq ?_) ?_
  · rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula]
    unfold width scale
    ring
  unfold controls
  gcongr <;> omega

theorem upper : keyBits k ≤ 33*(k+1)^19 := by
  change (N+1)*((N+1)*W+2*k+1+N*((N+1)*W))*W ≤ _
  have hn : N+1 ≤ 3*(k+1)^5 := by
    rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula]
    have := Nat.one_le_pow 5 (k+1) (Nat.succ_pos _)
    omega
  have hs : 2*k+1 ≤ 2*(k+1)^12 := by
    have hh := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 1 ≤ 12)
    rw [pow_one,Nat.succ_eq_add_one] at hh
    omega
  calc
    _ = (N+1)*((N+1)^2*W+(2*k+1))*W := by ring
    _ ≤ (3*(k+1)^5)*((3*(k+1)^5)^2*W+2*(k+1)^12)*W := by gcongr
    _ = _ := by unfold width scale; ring

theorem compare : controls k ≤ keyBits k ∧ keyBits k ≤ 5*controls k := by
  have := lower k
  have := upper k
  have := split k
  omega

/-! ## The linear-size target for the complete stored-key game -/

open IntervalCover.Circuit.Gates.Decode (budget)

/-- Randomized, nonuniform circuits. There is no limit on the
number of wires read. The multiplicative constant can depend on
the observer family and the bound need only hold eventually. -/
def Linear (F : Observers) : Prop :=
  ∃ c : ℕ, ∀ᶠ i in atTop, Mixture (StoredParity.Circuit.wires i) (F i) (c * controls i)

/-- The public rows are always available. Measuring size against
just the controls or against the complete stored view is equivalent. -/
theorem linear_iff (F : Observers) : Linear F ↔
    ∃ c : ℕ, ∀ᶠ i in atTop, Mixture (StoredParity.Circuit.wires i) (F i) (c * keyBits i) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,h.mono fun i hi ↦ budget hi (Nat.mul_le_mul_left c (compare i).1)⟩
  rintro ⟨c,h⟩
  refine ⟨c*5,h.mono fun i hi ↦ budget hi ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (compare i).2

def Protected (χ : Noises) : Prop := ∀ F : Observers, Linear F → Secure χ F

noncomputable def envelope (c : ℕ) : Polynomial ℕ :=
  Polynomial.C (c*33)*(Polynomial.X + Polynomial.C 1)^19

theorem degree (c : ℕ) : (envelope c).natDegree ≤ 19 := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  rw [Polynomial.natDegree_X_add_C,mul_one]

theorem enough (c : ℕ) : c * keyBits k ≤ (envelope c).eval k := by
  simp only [envelope,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,mul_assoc]
  exact Nat.mul_le_mul_left c (upper k)

theorem of_small {Q : Polynomial ℕ} {F : Observers} (hq : Q.natDegree ≤ 19)
    (hf : Small F Q) : Linear F := by
  refine ⟨Q.eval 1,Eventually.of_forall fun i ↦ budget (hf i) ?_⟩
  exact (Operational.growth_bound Q hq i).trans (Nat.mul_le_mul_left _ (by
    have := lower i
    omega))

theorem truncate {F : Observers} (h : Linear F) :
    ∃ (c : ℕ) (G : Observers), Small G (envelope c) ∧ ∀ᶠ i in atTop, G i = F i := by
  obtain ⟨c,hc⟩ := (linear_iff F).mp h
  let ok (i : ℕ) := Mixture (StoredParity.Circuit.wires i) (F i) (c * keyBits i)
  let G : Observers := fun i ↦ if ok i then F i else (fun _ ↦ pure false)
  refine ⟨c,G,?_,hc.mono fun i hi ↦ ite_eq_left hi⟩
  intro i
  change Mixture (StoredParity.Circuit.wires i) (G i) _
  by_cases hi : ok i
  · rw [show G i = F i from ite_eq_left hi]
    exact budget hi (enough i c)
  rw [show G i = (fun _ ↦ pure false) from ite_eq_right hi]
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ false,fun _ ↦ zero_le_one,
    by simp,fun _ ↦ (Builds.constant _ false).budget (Nat.zero_le _),fun _ ↦ ?_⟩
  simp

theorem through (χ : Noises) : Protected χ ↔ Operational.Through χ 19 := by
  refine ⟨fun h _ f hp hf ↦ h f (of_small hp hf),?_⟩
  intro h F hf
  obtain ⟨c,G,hg,he⟩ := truncate hf
  refine negligible_of_eventuallyLE ?_ (h _ G (degree c) hg)
  filter_upwards [he] with i hi
  rw [hi]

end

end FormalProof4FHE.LWE.GSWOneCircular.KeyLinear
