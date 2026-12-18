module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalProgram

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13RustCost
open InputIndexedOracle MeasureTheory
open WhirDynamicGame (Registry Realization)
open WhirConcreteV13Protocol (Pads)
open WhirHonestNativePublic (Trusted)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirConcreteV13ClassicalMachine (Machine Receipt run)
open WhirConcreteV13ClassicalCost (work charge total checks attempts)
open WhirConcreteV13ClassicalResources (queries registrations traffic time)
open WhirConcreteV13ClassicalRandom (Family ideal output)
open WhirHonestStreamPrice (cap)
noncomputable section

variable {n : ℕ} {S Ω : Type}

/-- Prepayment is independent of whether the verifier short-circuits. -/
def price : Receipt n → ℕ
  | .localStep | .publicKey => 0
  | .read .. | .register .. => 2
  | .submit .. => 1 + cap

abbrev bill (l : List (Receipt n)) := total price l

theorem formula (l : List (Receipt n)) :
    bill l = 2 * total queries l + 2 * total registrations l +
      total attempts l + cap * total attempts l := by
  induction l with
  | nil => simp [bill,total]
  | cons e l ih =>
    cases e <;> simp only [bill,total,List.map_cons,List.sum_cons,price,queries,
      registrations,attempts, Nat.mul_add,Nat.mul_one,Nat.mul_zero] at * <;> omega

theorem funded (l : List (Receipt n)) (bound : total checks l ≤ cap * total attempts l) :
    work l ≤ bill l := by
  rw [formula,WhirConcreteV13ClassicalResources.decomposition]
  exact Nat.add_le_add_left bound _

theorem clock (l : List (Receipt n)) :
    bill l ≤ 2 * l.length + cap * total attempts l := by
  induction l with
  | nil => simp [bill,total]
  | cons e l ih =>
    cases e <;> simp only [bill,total,List.map_cons,List.sum_cons,List.length_cons,
      price,attempts,Nat.mul_add,Nat.mul_one,Nat.mul_zero] at * <;> omega

/-- Local transitions, raw query traffic, and the prepaid service allowance
are separate resources. A ticket buys the entire verifier call. -/
def resources (l : List (Receipt n)) :=
  l.length + total traffic l + bill l

theorem dominates (l : List (Receipt n)) (bound : total checks l ≤ cap * total attempts l) :
    time l ≤ resources l := by
  unfold time resources
  rw [formula]
  omega

theorem additive (l r : List (Receipt n)) :
    resources (l ++ r) = resources l + resources r := by
  simp only [resources,bill,List.length_append,WhirConcreteV13ClassicalCost.add]
  omega

theorem execution (t : Trusted) (pads : Fin n → Pads) (z : Realization n)
    (d : Registry n) (u : World) (m : Machine n S) (T : ℕ) (s : S) :
    let l := (run t pads z u m T s d).trace
    work l ≤ bill l ∧ bill l ≤ 2*T + cap * total attempts l ∧ time l ≤ resources l := by
  have h := WhirConcreteV13ClassicalCost.bounded t pads z d u m T s
  exact ⟨funded _ h.2,(clock _).trans (Nat.add_le_add (Nat.mul_le_mul_left _ h.1) le_rfl),
    dominates _ h.2⟩

variable (fit : n ≤ 2^64) (F : Family n Ω S)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def failure (W : ℕ) := {x : Ω × Raw n | ∃ j,
  (output fit F x j).bad ∧ bill (output fit F x j).trace ≤ W}

theorem prepaid (W : ℕ) :
    ideal μ n (failure fit F W) ≤ (W : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (WhirConcreteV13ClassicalRandom.security fit F μ W)
  rintro x ⟨j,bad,le⟩
  exact ⟨j,bad,(execution (WhirConcreteV13ClassicalVisible.key (F.key x.1) x.2.2)
    (F.pads x.1) (session fit x.2) (fun _ => none) x.2.2 (F.code x.1) j (F.initial x.1)).1.trans le⟩

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13RustCost
