module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionPrice
import all FormalProof4FHE.HasteBoots.WhirHonestScalarTail

@[expose] public section
/-! Exact exhaustion weights for the shared four-coefficient sampler. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarCount
open NativeFields (goldilocksModulus)
open BudgetedUniformSequence (mass completion_eq_mass)
open CanonicalCoefficientVector (scalar scalar_law completion)
open WhirHonestScalarLoss (loss)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section

def base : ℕ := 2^64
def misses := base - goldilocksModulus

/-- Number of length-f input sequences with fewer than n successful coefficients. -/
def weight : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _+1 => 1
  | f+1, n+1 => misses * weight f (n+1) + goldilocksModulus * weight f n

private theorem counts :
    let p := goldilocksModulus
    let r := Pr{let x ← scalar p 1}[x = none]
    let a := completion p 1
    r * base = misses ∧ a * base = p := by
  intro p r a
  have total : r + a = 1 := WhirHonestScalarTail.split _
  have fin : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hit : 1 - r = (p : ENNReal) / (base : ENNReal) := by
    unfold r
    rw [WhirHonestScalarTail.reject,RejectionSampling.one_sub_reject]
    have bits : CanonicalByteSampler.bits p = 64 := by unfold p; decide +kernel
    simpa only [bits,base,Finset.filter_true,Finset.card_univ,Fintype.card_fin] using
      CanonicalByteSampler.hit_fraction p (by unfold p; decide +kernel) (fun _ => True)
  have eq : a = 1 - r := by
    apply (ENNReal.add_left_inj fin).mp
    rw [add_comm a,total,tsub_add_cancel_of_le (show r ≤ 1 from prEvent_le_one _)]
  have pos : 0 < base := by decide
  have good : a * base = p := by
    rw [eq,hit,ENNReal.div_mul_cancel (by positivity) (by finiteness)]
  refine ⟨?_,good⟩
  apply (ENNReal.add_left_inj (by finiteness : (p : ENNReal) ≠ ⊤)).mp
  rw [← Nat.cast_add,show misses + p = base from by unfold p; decide,← good,← add_mul,total,one_mul]

private theorem scale (r a : ENNReal) (hr : r * base = misses) (ha : a * base = goldilocksModulus)
    (f n : ℕ) : mass r a f n * (base : ENNReal)^f + weight f n = (base : ENNReal)^f := by
  induction f generalizing n with
  | zero => cases n <;> simp [mass,weight]
  | succ f ih =>
    cases n with
    | zero => simp [mass,weight]
    | succ n =>
      have sum : (misses : ENNReal) + goldilocksModulus = base := by
        rw [← Nat.cast_add,show misses + goldilocksModulus = base from by decide]
      rw [mass,weight,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,pow_succ]
      calc
        _ = r * base * (mass r a f (n+1) * (base : ENNReal)^f) + misses * (weight f (n+1) : ENNReal) +
            (a * base * (mass r a f n * (base : ENNReal)^f) +
              goldilocksModulus * (weight f n : ENNReal)) := by ring
        _ = _ := by rw [hr,ha,← mul_add,← mul_add,ih,ih,← add_mul,sum,mul_comm]

theorem exactLoss (f : ℕ) : loss f * (base : ENNReal)^f = weight f 4 := by
  unfold loss
  rw [completion_eq_mass _ _ (scalar_law goldilocksModulus (by decide +kernel) 1)]
  have h := scale _ _ counts.1 counts.2 f 4
  generalize mass _ _ f 4 = m at h ⊢
  have pos : 0 < base := by decide
  have le : m ≤ 1 := by
    apply (ENNReal.mul_le_mul_iff_left (by positivity : (base : ENNReal)^f ≠ 0) (by finiteness)).mp
    rw [one_mul]
    exact le_self_add.trans h.le
  have fin : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top le
  apply (ENNReal.add_left_inj (by finiteness : m * (base : ENNReal)^f ≠ ⊤)).mp
  rw [← add_mul,tsub_add_cancel_of_le le,one_mul,add_comm]
  exact h.symm

/-- A linear number of updates suffices for the four coefficients. -/
def counters : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1,1,1,1)
  | f+1 =>
    let (a,b,c,d) := counters f
    (misses*a, misses*b + goldilocksModulus*a, misses*c + goldilocksModulus*b,
      misses*d + goldilocksModulus*c)

def missing (f : ℕ) := (counters f).2.2.2

theorem tally (f : ℕ) : missing f = weight f 4 := by
  have all : counters f = (weight f 1,weight f 2,weight f 3,weight f 4) := by
    induction f with
    | zero => rfl
    | succ f ih =>
      rw [counters,ih]
      simp only [weight,mul_zero,add_zero]
  rw [missing,all]

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarCount
