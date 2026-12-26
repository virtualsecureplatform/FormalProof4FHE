module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCost

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalResources
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine
open WhirConcreteV13ClassicalCost (charge total checks attempts octets work bounded)
open WhirHonestStreamPrice (cap)
variable {n : ℕ} {S : Type}

/-- A read returns any consecutive part of a SHAKE stream at one command. -/
def queries : Receipt n → ℕ
  | .read .. => 1
  | _ => 0

def registrations : Receipt n → ℕ
  | .register .. => 1
  | _ => 0

theorem decomposition (l : List (Receipt n)) :
    work l = 2 * total queries l + 2 * total registrations l +
      total attempts l + total checks l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e <;> simp only [work,total,List.map_cons,List.sum_cons,charge,queries,
      registrations,attempts,checks] at * <;> omega

theorem count (l : List (Receipt n)) : total attempts l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    cases e <;> simp only [total,List.map_cons,List.sum_cons,attempts,List.length_cons] at * <;> omega

/-- A more conservative accounting includes private transitions and both
input and output traffic for raw reads. No instruction timing assumption
is needed for the sharper protocol accounting. -/
def traffic : Receipt n → ℕ
  | .read x _ len _ => x.length + len
  | _ => 0

def time (l : List (Receipt n)) :=
  l.length + total queries l + total registrations l + total checks l + total traffic l

theorem overhead (l : List (Receipt n)) : work l ≤ time l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    cases e <;> simp only [work,time,total,List.map_cons,List.sum_cons,List.length_cons,
      charge,traffic,queries,registrations,checks] at * <;> omega

theorem composed (a b : List (Receipt n)) : time (a ++ b) = time a + time b := by
  simp only [time,List.length_append,WhirConcreteV13ClassicalCost.add]
  omega

variable (t : Trusted) (pads : Fin n → Pads) (z : Realization n)
    (d : Registry n) (u : World) (m : Machine n S) (fuel : ℕ) (s : S)

theorem clock :
    let l := (run t pads z u m fuel s d).trace
    work l ≤ 2*fuel + cap * total attempts l ∧ work l ≤ (2+cap)*fuel := by
  let l := (run t pads z u m fuel s d).trace
  have h := bounded t pads z d u m fuel s
  have le := (WhirConcreteV13ClassicalCost.budget l).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ h.1) h.2)
  rw [add_mul]
  exact ⟨le,le.trans (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_left _ ((count l).trans h.1)))⟩

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalResources
