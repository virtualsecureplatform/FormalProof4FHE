module
public import FormalProof4FHE.HasteBoots.HayateRoots

@[expose] public section
/-!
# Simultaneous protection at adaptive classical snapshots

After any prefix of a classical shared-oracle execution, a fixed reader
may specify a batch of public roots and descriptors using the history
and the cache at that time. It can do this again at each prefix. The
conclusion holds for every selection from these batches, even when the
selection of the times and roots is made at the end of the execution.

The probability space is the classical input-indexed random oracle.
This calculation does not supply a cache for a quantum algorithm.
-/
namespace FormalProof4FHE.HasteBoots.HayateSnapshots

open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine
open NativeRootMessage (Digest)
open WhirMerkleCache (cache chosen cache_eq prefix_seen)
open WhirMultiProof (Cache Collision Adds targets)
open WhirCacheAgreement (Extends)
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

structure Watch where
  set : Cache → Finset Digest
  small : ∀ old, (set old).card ≤ 2^22

def group (lift : Bool) (ctx commitment : Digest) (b : ℕ) (small : b ≤ 21) : Watch where
  set old := HayateRoots.watch lift ctx old commitment b
  small old := (HayateRoots.limit _ _ _ _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ small))

def tree (root : Digest) (b : ℕ) (small : b ≤ 21) : Watch where
  set old := targets old root b
  small old := (WhirMultiProof.target_bound _ _ _).trans ((Nat.sub_le _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ small)))

structure Batch where
  count : ℕ
  small : count ≤ 2^18
  entry : Fin count → Watch

def Batch.set (a : Batch) (old : Cache) := univ.biUnion (fun i => (a.entry i).set old)

theorem Batch.bound (a : Batch) (old : Cache) : (a.set old).card ≤ 2^40 := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => (a.entry i).small old)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ a.small).trans (by decide +kernel)

theorem Batch.sub (a : Batch) (old : Cache) (i : Fin a.count) :
    (a.entry i).set old ⊆ a.set old :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

variable {S A : Type}

abbrev Reader (S A : Type) := ℕ → ((S ⊕ A) × List Observation) → Cache → Batch

variable (step : S → Command S A) (start : S) (q : ℕ) (read : Reader S A)

def pick (i : ℕ) (h : (S ⊕ A) × List Observation) (old : Cache) := (read i h old).set old

def registered (u : World) (old : Cache) (t : Finset Digest) :=
  ∃ i : Fin (q+1), old = cache step start i u ∧ t ⊆ chosen step start i (pick read i) u

def lost (u : World) := ∃ old t, registered step start q read u old t ∧
  (Collision old ∨ Adds old (cache step start q u) t)

theorem extends_final {u : World} {old : Cache} {t : Finset Digest}
    (ok : registered step start q read u old t) : Extends old (cache step start q u) := by
  obtain ⟨i,rfl,_⟩ := ok
  intro x d h
  rw [cache_eq] at h ⊢
  exact ⟨prefix_seen _ _ (Nat.le_of_lt_succ i.isLt) u x h.1,h.2⟩

def risk (q : ℕ) : ENNReal :=
  ((q+1 : ℕ) : ENNReal) * (q * (((max q (2^40) : ℕ) : ENNReal) / 2^512))

theorem bound : law {u | lost step start q read u} ≤ risk q := by
  let e (i : Fin (q+1)) := {u | Collision (cache step start i u) ∨
    Adds (cache step start i u) (cache step start q u) (chosen step start i (pick read i) u)}
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law e).trans ?_)
  · rintro u ⟨_,_,⟨i,rfl,sub⟩,bad⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rcases bad with c|⟨x,d,inT,hf,ho⟩
    · exact Or.inl c
    exact Or.inr ⟨x,d,sub inT,hf,ho⟩
  have each (i : Fin (q+1)) : law (e i) ≤
      (q : ENNReal) * (((max q (2^40) : ℕ) : ENNReal) / 2^512) := by
    have le := Nat.le_of_lt_succ i.isLt
    refine (WhirMerkleCache.bound step start i (pick read i) q (max q (2^40)) le
      (fun _ => (Batch.bound _ _).trans (le_max_right _ _))).trans ?_
    rw [max_eq_right (le.trans (le_max_left q (2^40)))]
  simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => each i)

theorem numeric (le : q ≤ 2^64) : risk q ≤ 1/2^319 := by
  have h : max q (2^40) ≤ 2^64 := max_le le (by decide +kernel)
  have h' : q+1 ≤ 2^65 := by omega
  have a : ((q+1 : ℕ) : ENNReal) ≤ 2^65 := by exact_mod_cast h'
  have b : (q : ENNReal) ≤ 2^64 := by exact_mod_cast le
  have c : ((max q (2^40) : ℕ) : ENNReal) ≤ 2^64 := by exact_mod_cast h
  refine (mul_le_mul a (mul_le_mul b (ENNReal.div_le_div_right c _) bot_le bot_le)
    bot_le bot_le).trans ?_
  apply le_of_eq
  rw [← mul_div_assoc,← mul_div_assoc,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness),← pow_add,← pow_add,← pow_add,mul_one]

theorem protected_all (le : q ≤ 2^64) :
    ∃ bad : Set World, law bad ≤ 1/2^319 ∧
      ∀ u ∉ bad, ∀ old t, registered step start q read u old t →
        Extends old (cache step start q u) ∧ ¬ Collision old ∧ ¬ Adds old (cache step start q u) t := by
  refine ⟨_,(bound step start q read).trans (numeric q le),?_⟩
  intro u good old t reg
  exact ⟨extends_final _ _ _ _ reg,fun c => good ⟨old,t,reg,.inl c⟩,fun c => good ⟨old,t,reg,.inr c⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSnapshots
