module
public import FormalProof4FHE.HasteBoots.ConcreteNTTGoldPlan
@[expose] public section

/-! Original prime64::ConcreteTable::new word-formula wrapper. Goldilocks::new
copies the raw u64; canonicality is derived from Plan construction, not imposed
by a replacement field conversion. Error and panic outcomes remain distinct.
Rust representation/transmute, allocation, usize shifts, cache/concurrency,
optimized transforms and physical refinement remain separate obligations. -/
namespace FormalProof4FHE.HasteBoots.ConcreteNTTGoldTable
open ConcreteNTTLimbArithmetic (Limb)

structure Table where
  root : Limb
  plan : ConcreteNTTGoldPlan.Plan
  deriving DecidableEq, Repr

inductive Outcome where
  | created (table : Table)
  | tableError
  | assertionFailure
  | indexFailure
  deriving DecidableEq, Repr

def newTable (logSize : ℕ) : Outcome :=
  match ConcreteNTTGoldPlan.goldilocks logSize with
  | .rejected => .tableError
  | .assertionFailure => .assertionFailure
  | .indexFailure => .indexFailure
  | .constructed plan => .created ⟨plan.root,plan⟩

theorem origin (logSize : ℕ) (table : Table) (returned : newTable logSize = .created table) :
    ConcreteNTTGoldPlan.goldilocks logSize = .constructed table.plan ∧ table.root = table.plan.root := by
  unfold newTable at returned
  split at returned
  · cases returned
  · cases returned
  · cases returned
  · rename_i plan executed
    cases returned
    exact ⟨executed,rfl⟩

theorem plan_certified (logSize : ℕ) (table : Table) (returned : newTable logSize = .created table) :
    ConcreteNTTGoldPlan.Certified table.plan logSize :=
  ConcreteNTTGoldPlan.goldilocks_certified logSize table.plan (origin logSize table returned).1

theorem root_canonical (logSize : ℕ) (table : Table) (returned : newTable logSize = .created table) :
    table.root.val < NativeFields.goldilocksModulus := by
  have constructed := origin logSize table returned
  rw [constructed.2]
  exact ConcreteNTTGoldPlan.root_canonical logSize table.plan constructed.1

theorem root_primitive (logSize : ℕ) (table : Table) (returned : newTable logSize = .created table) :
    IsPrimitiveRoot (table.root.val : NativeFields.Goldilocks) (2^(logSize+1)) := by
  have constructed := origin logSize table returned
  rw [constructed.2]
  exact (plan_certified logSize table returned).root

/-- A successful table retains the output of the word-level root search.
The later twiddle construction cannot change that root. -/
theorem root_from_search (logSize expected : Nat) (table : Table)
    (returned : newTable logSize = .created table)
    (search : ConcreteNTTWordRootConstruction.construct NativeFields.goldilocksModulus logSize = .root expected) :
    table.root.val = expected := by
  obtain ⟨built,root⟩ := origin logSize table returned
  obtain ⟨stage,staged,plan⟩ := ConcreteNTTGoldPlan.origin logSize table.plan built
  have prepared := ConcreteNTTConstructedTwiddles.goldilocks_origin logSize stage staged
  let modulus := ConcreteNTTPlanRootPowers.goldilocksDivisor
  have valid : 1 < modulus.val := by decide
  let state := ConcreteNTTDiv64Initialization.buildState modulus valid
  have initialized : ConcreteNTTDiv64Initialization.new modulus = .initialized state := by
    simp only [ConcreteNTTDiv64Initialization.new,dite_eq_left valid]
    rfl
  change ConcreteNTTPlanRootPowers.goldilocks logSize = _ at prepared
  unfold ConcreteNTTPlanRootPowers.goldilocks at prepared
  rw [initialized] at prepared
  simp only at prepared
  split at prepared
  · cases prepared
  rw [ConcreteNTTPlanRootPowers.goldilocks_prime_gate] at prepared
  have known := ConcreteNTTInitializedRootConstruction.construct_eq state
    (ConcreteNTTDiv64Initialization.initialize_correct modulus valid) logSize (by change 3 ≤ NativeFields.goldilocksModulus; decide)
  change ConcreteNTTInitializedRootConstruction.construct state logSize =
    ConcreteNTTWordRootConstruction.construct NativeFields.goldilocksModulus logSize at known
  rw [search] at known
  simp only [ConcreteNTTPlanRootPowers.finish,known] at prepared
  split at prepared
  · cases prepared
  · have value := congrArg (fun t : ConcreteNTTPlanRootPowers.Table => t.root.val)
      (ConcreteNTTPlanRootPowers.Outcome.prepared.inj prepared)
    rw [root,plan]
    change stage.rootPowers.root.val = expected
    rw [← value]
    apply ConcreteNTTInitializedSearch.word_value
    exact (ConcreteNTTWordRootConstruction.construct_root_lt _ _ _ (by decide) (by decide) search).trans (by decide)

/-- The retained table roots agree with the calibrated SIMD root words. -/
theorem calibrated_root_words (table : Table) :
    (newTable 5 = .created table → table.root.val = 549755813888) ∧
    (newTable 9 = .created table → table.root.val = 11353340290879379826) ∧
    (newTable 10 = .created table → table.root.val = 455906449640507599) := by
  refine ⟨fun run => root_from_search 5 _ table run ?_,
    fun run => root_from_search 9 _ table run ?_,
    fun run => root_from_search 10 _ table run ?_⟩ <;> decide +kernel

theorem original_initialization (logSize : ℕ) (table : Table) (returned : newTable logSize = .created table) :
    ConcreteNTTDiv64Initialization.new table.plan.modulus = .initialized table.plan.divisor :=
  ConcreteNTTGoldPlan.original_initialization logSize table.plan (origin logSize table returned).1

theorem no_indexFailure (logSize : ℕ) : newTable logSize ≠ .indexFailure := by
  unfold newTable
  cases executed : ConcreteNTTGoldPlan.goldilocks logSize with
  | rejected => exact Outcome.noConfusion
  | assertionFailure => exact Outcome.noConfusion
  | indexFailure => exact (ConcreteNTTGoldPlan.no_indexFailure logSize executed).elim
  | constructed plan => exact Outcome.noConfusion

end FormalProof4FHE.HasteBoots.ConcreteNTTGoldTable
