module
public import FormalProof4FHE.HasteBoots.WhirHonestFork

@[expose] public section
/-! Exact conditions for the verifier's group preparation on a shared
world, without a separate successful preparation hypothesis. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrepare
open InputIndexedOracle NativeTranscript
open WhirGroundQueries (answer)
open WhirForkExecution (Check next)
open WhirProofProgram (prepare binding each ensure filled)
open WhirGroupSlots (Info Table Row Matches Accepted Full empty fill)
open WhirCacheAgreement (Commitments)
noncomputable section

variable {A B : Type} (w : World)

theorem success (p : Check A) (f : A → Check B) (b : B) :
    answer (next p f) w = some b ↔ ∃ x, answer p w = some x ∧ answer (f x) w = some b := by
  unfold answer next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 <;> simp [OracleProgram.run]

theorem ensure_iff (q : Prop) [Decidable q] (p : Check A) (x : A) :
    answer (ensure q p) w = some x ↔ q ∧ answer p w = some x := by
  unfold ensure
  split <;> simp_all [answer,OracleProgram.run]

theorem every (f : A → Check Unit) (xs : List A) :
    answer (each f xs) w = some () ↔ ∀ i ∈ xs, answer (f i) w = some () := by
  induction xs with
  | nil => simp [each,answer,OracleProgram.run]; rfl
  | cons i xs ih =>
    have unit : (∃ x, answer (f i) w = some x) ↔ answer (f i) w = some () :=
      ⟨fun ⟨_,e⟩ => e,fun e => ⟨(),e⟩⟩
    simp [each,success,ih,unit]

variable (d : Info) (c : Commitments)

def Roots := ∀ i, Matches d c (fun x => some (block w x 0 64)) i

theorem matches_root (i : Row) :
    answer (binding d c i) w = some () ↔ Matches d c (fun x => some (block w x 0 64)) i := by
  have ret : answer (.pure (some ())) w = some () := rfl
  have read (x : Input) : answer (WhirProofProgram.hash x) w = some (block w x 0 64) := rfl
  dsimp only [binding,Matches]
  split
  · simp only [ensure_iff,ret,and_true]
  · simp [success,ensure_iff,read,ret]

theorem full (t : Table) : filled t ↔ Full t := by
  simp [filled,Full,Option.isSome_iff_exists]

theorem prepared (count : ℕ) (t : Table) :
    answer (prepare d c count) w = some t ↔
      Accepted d t ∧ count = t.keys.length ∧ Roots w d c := by
  have ret (x : Table) : answer (.pure (some x)) w = some t ↔ x = t := Iff.of_eq (Option.some.injEq x t)
  have all : answer (each (binding d c) (List.finRange 4)) w = some () ↔ Roots w d c := by
    simp [every,Roots,matches_root]
  unfold prepare Accepted
  cases fill d empty (List.ofFn id) with
  | none => simp [answer,OracleProgram.run]
  | some x =>
    simp only [ensure_iff,full,success,ret,Option.some.injEq]
    by_cases eq : x = t
    · subst x
      simp [all,and_assoc]
    · simp [eq]

end
end FormalProof4FHE.HasteBoots.WhirHonestPrepare
