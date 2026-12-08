module
public import FormalProof4FHE.HasteBoots.NativeGoldPcsProgram
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open InputIndexedOracle (Input World)
open OracleProgram (Program run)
noncomputable section

private def scheduleHashes {A : Type} (value : A) : ℕ → Program A
  | 0 => .pure value
  | n+1 => .hash (List.replicate n 0) (fun _ => scheduleHashes value n)

private theorem scheduled_keys {A : Type} (value : A) (n : ℕ) (world : World) (fallback : ℕ) :
    ((run (scheduleHashes value n) world).run.2.map
      (fun obs => match obs with | .hash k _ => k.length | _ => fallback)) = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scheduleHashes,run,ObservationReplay.run_bind,ObservationReplay.hash,WriterT.run_mk,
      List.cons_append,List.nil_append,List.map_cons,List.length_replicate,List.range_succ,List.reverse_append,
      List.reverse_cons,List.reverse_nil,ih]

/-- The trusted scheduler interface alone gives no uniform bound on distinct
oracle keys per invocation, even when its return decision is always to stop. -/
theorem scheduler_arbitrarily_many_hashes (n : ℕ) :
    ∃ choose : NativeGoldPcsProgram.Scheduler Unit, ∀ work workers world,
      ((run (choose work workers ()) world).run.2.map
        (fun obs => match obs with | .hash key _ => key.length | _ => n+1)) = (List.range n).reverse := by
  exact ⟨fun _ _ _ => scheduleHashes (none,()) n, fun _ _ _ => scheduled_keys _ _ _ _⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
