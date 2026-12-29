module
public import FormalProof4FHE.HasteBoots.HayateDigestLog
public import FormalProof4FHE.HasteBoots.HayateQueryRun

@[expose] public section
/-!
# Exact query counts and preservation of the digest database

Each step with a request contributes one entry. A local step
contributes none, including when the verifier has already halted.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryLog

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open HayateXofReader (Verifier run old)
open HayateCalls (track)
open HayateArchive (book cache capture)
open HayateQueryRun (machine start)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {m : ℕ} {S : Type} (v : Verifier m S) (w : World) (s : S) (j : ℕ)

def count := (book v w s j).length

theorem succ : count v w s (j+1) =
    count v w s j + if (v.ask j (run v w s j)).isSome then 1 else 0 := by
  rw [count,count,HayateArchive.next,List.length_append]
  cases v.ask j (run v w s j) <;> rfl

theorem bound : count v w s j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ i ih => rw [succ]; split <;> omega

theorem tracked : book (track v) w (s,[]) j = book v w s j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [HayateArchive.next,HayateArchive.next,ih,HayateCalls.actual]
    rfl

theorem captured : book (capture v) w (s,[]) j = book v w s j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [HayateArchive.next,HayateArchive.next,ih]
    have eq : (run (capture v) w (s,[]) i).1 = run v w s i := HayateArchive.value ..
    have ask : (capture v).ask i (run (capture v) w (s,[]) i) = v.ask i (run v w s i) :=
      congrArg (v.ask i) eq
    rw [ask]

theorem digest (x : InputIndexedOracle.Input) (d : Digest) :
    cache (book v w s j) x = some d ↔ old v w s j x = some d := by
  constructor
  · intro h
    obtain ⟨no,rfl,i,lt,a,hit,rfl⟩ := HayateDigestLog.recorded v w s j h
    exact (HayateXofReader.available v w s j ⟨a,no⟩).mpr ⟨i,lt,hit⟩
  intro h
  obtain ⟨no,eq,i,lt,a,hit,addr⟩ := HayateXofReader.no_other _ _ _ _ h
  exact (HayateDigestLog.receipt v w s j x d no).mpr ⟨eq,i,lt,a,hit,addr⟩

theorem equal : cache (book v w s j) = old v w s j := by
  funext x
  cases h : cache (book v w s j) x with
  | some d => exact ((digest v w s j x d).mp h).symm
  | none =>
    cases g : old v w s j x with
    | none => rfl
    | some d => exact h.symm.trans ((digest v w s j x d).mpr g)

theorem agree (n : ℕ) (cap : count v w s j ≤ n) :
    old (machine v j) w (start v j s) n = old v w s j := by
  rw [← equal,← equal]
  exact congrArg cache (HayateQueryRun.finished v j w s n cap).2

end
end FormalProof4FHE.HasteBoots.HayateQueryLog
