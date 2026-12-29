module
public import FormalProof4FHE.HasteBoots.HayateHashProgram

@[expose] public section
/-!
# Sequences of public setup hashes

Each slot consumes one call even when two inputs coincide. Outputs
are stored in slot order.
-/
namespace FormalProof4FHE.HasteBoots.HayateHashList

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open HayateHashProgram (value trace Fits Loaded step fit_hash bind_fit bind_value
  bind_trace bind_loaded loaded_hash hash_value)
open HayateDigestLog (Test)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 17500

def many : {n : ℕ} → (Fin n → Input) → Program (Fin n → Digest)
  | 0, _ => .pure Fin.elim0
  | n+1, f =>
    OracleProgram.bind (WhirHonestRootProgram.hash (f 0)) fun h =>
    OracleProgram.bind (many (n := n) (fun i => f i.succ)) fun v =>
    .pure (Fin.cons h v)

variable (w : World) {n : ℕ} (f : Fin n → Input)

theorem result : value w (many f) = fun i => HayateOracleSetup.hash w (f i) := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [many,bind_value,bind_value,ih,hash_value]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    rfl

theorem length : (trace w (many f)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [many,bind_trace,bind_trace,List.length_append,List.length_append,ih]
    change 1+(n+0) = n+1
    omega

theorem fits (m : ℕ) (h : ∀ i, (f i).length ≤ m ∧ ¬ HayateDomains.challenge (f i)) :
    Fits w (many f) m := by
  induction n with
  | zero => exact fun _ h => (List.not_mem_nil h).elim
  | succ n ih =>
    rw [many,bind_fit,bind_fit,fit_hash]
    exact ⟨h 0,ih _ (fun j => h j.succ),fun _ h => (List.not_mem_nil h).elim⟩

theorem seen (test : Test) (h : Loaded w (many f) test) (i : Fin n) :
    test (f i) (value w (many f) i) := by
  rw [result]
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [many,bind_loaded,bind_loaded,loaded_hash] at h
    refine Fin.cases h.1 (fun j => ?_) i
    exact ih (fun r => f r.succ) h.2.1 j

end
end FormalProof4FHE.HasteBoots.HayateHashList
