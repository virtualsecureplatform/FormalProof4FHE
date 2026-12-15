module
public import FormalProof4FHE.HasteBoots.WhirHonestPostRisk

@[expose] public section
/-! Each of the four group bindings requires at most one hash.
Failed preparation and the initial child fork are included. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrepareCost
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeBabyBearLookupLogBudget (Entries)
open WhirProofProgram (prepare binding each ensure)
open WhirGroupSlots (Info Row)
open WhirCacheAgreement (Commitments)
open WhirHonestStageRisk (seqCost)
open WhirForkExecution (Check)
noncomputable section

variable (w : World)

theorem child (pr : Digest) (p : WhirAuxFork.Parent) :
    Entries (WhirForkVerifier.beginChild pr p) w 7 := by
  unfold WhirForkVerifier.beginChild
  apply Entries.bind _ _ _ 7 0
  · unfold Entries WhirAuxFork.fork
    rw [TypedTranscriptChild.run_forkCore]
    exact le_rfl
  · exact Entries.pure _ _ _

private theorem guardCost {A : Type} {cond : Prop} [Decidable cond]
    {p : Check A} {n : ℕ} (ok : Entries p w n) : Entries (ensure cond p) w n := by
  unfold ensure
  split
  · exact ok
  · exact Entries.pure _ _ _

variable (d : Info) (c : Commitments)

theorem row (i : Row) : Entries (binding d c i) w 1 := by
  unfold binding
  dsimp only
  split
  · exact guardCost w (Entries.pure _ _ _)
  · apply seqCost (u := 1) (v := 0) w
    · exact le_rfl
    · exact fun _ => guardCost w (Entries.pure _ _ _)

theorem rows (xs : List Row) : Entries (each (binding d c) xs) w xs.length := by
  induction xs with
  | nil => exact Entries.pure _ _ _
  | cons i xs ih =>
    rw [each,List.length_cons,Nat.add_comm]
    exact seqCost w (row w d c i) fun _ => ih

theorem bound (count : ℕ) : Entries (prepare d c count) w 4 := by
  unfold prepare
  split
  · exact Entries.pure _ _ _
  · apply guardCost
    apply seqCost (u := 4) (v := 0) w
    · simpa using rows w d c (List.finRange 4)
    · exact fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestPrepareCost
