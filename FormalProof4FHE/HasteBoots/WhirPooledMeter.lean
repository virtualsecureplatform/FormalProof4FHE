module
public import FormalProof4FHE.HasteBoots.WhirMultiRead

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledMeter

open InputIndexedOracle NativeTranscript OracleProgram
open WhirHonestAdaptivePlan (value cost result charge)
open WhirSharedMachine (shared)
noncomputable section

variable {A : Type}

def count : Program A → ℕ → Program (A × ℕ)
  | .pure a, k => .pure (a,k)
  | .start x p, k => .start x (count p (k+1))
  | .read x i n f, k => .read x i n fun s => count (f s) (k+1)
  | .hash x f, k => .hash x fun s => count (f s) (k+1)

theorem runCount (p : Program A) (w : World) (k : ℕ) :
    (run (count p k) w).run =
      (((run p w).run.1,k+(run p w).run.2.length),(run p w).run.2) := by
  induction p generalizing k with
  | pure => rfl
  | _ =>
    simp only [count,run,ObservationReplay.run_bind,ObservationReplay.start,
      ObservationReplay.read,ObservationReplay.hash,WriterT.run_mk,List.length_append,
      List.length_cons,List.length_nil,Nat.add_assoc,Nat.zero_add, *]

def meter (W : ℕ) (p : Program A) : Program (Option (A × ℕ)) :=
  OracleProgram.bind (NativeProgramPrefix.take W (count p 0)) fun s =>
    .pure (s.elim (fun _ => none) some)

theorem measured (W : ℕ) (p : Program A) (u : World) :
    value (meter W p) u = (if cost p u ≤ W then some (value p u,cost p u) else none) ∧
    cost (meter W p) u = min W (cost p u) := by
  rw [meter,result,charge]
  have a := WhirPrefixCongruence.prefix_data (count p 0) (shared u) W
  rw [runCount,zero_add] at a
  constructor
  · change Sum.elim _ _ (run (NativeProgramPrefix.take W (count p 0)) (shared u)).run.1 = _
    rw [NativeProgramPrefix.take_run]
    by_cases h : cost p u ≤ W
    · rw [ite_eq_left h,(a.2.2 _).mpr ⟨h,rfl⟩];rfl
    · rw [ite_eq_right h]
      cases eq : (runPrefix W (count p 0) (shared u)).run.1 with
      | inl => rfl
      | inr b => exact (h ((a.2.2 b).mp eq).1).elim
  · change (run (NativeProgramPrefix.take W (count p 0)) (shared u)).run.2.length + 0 = _
    rw [Nat.add_zero,NativeProgramPrefix.take_run,a.1,List.length_take]
    rfl

end
end FormalProof4FHE.HasteBoots.WhirPooledMeter
