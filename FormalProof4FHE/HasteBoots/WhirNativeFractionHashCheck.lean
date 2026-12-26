module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyScalar

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionHashCheck
open WhirNativeFractionRootMeter (meter weight)
open WhirNativeFractionMeter (Log answers)
open WhirNativeFractionVerifyMeter (sentBytes rateBlocks)
open WhirNativeFractionAuthTraffic (sponge)
open WhirNativeFractionInstanceGroups (groups)
open WhirNativeFractionAuthBase (row mask chain reduce)
open WhirMultiProof (Entry Group group)
open WhirGroupSlots (Row Table Accepted)
open WhirCacheAgreement (Commitments)
open WhirProofRounds (Opening authenticate)
open WhirProofProgram (Base base hash leaves level tree ensure verify)
open WhirForkExecution (Check next)
open WhirSharedMachine (shared)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open InputIndexedOracle (Input World)
noncomputable section

variable {A B : Type} {p : Check A} {w : World}

def OnlyHashes (l : Log) := ∀ o ∈ l, ∃ u v : Input, o = Observation.hash u v ∧ v.length = 64

def HashCheck (w : World) (p : Check A) :=
  OnlyHashes (OracleProgram.run p (shared w)).run.2

theorem OnlyHashes.traffic {l : Log} (ok : OnlyHashes l) :
    l.length = (l.map (weight (fun _ => 1))).sum ∧ sentBytes l = (l.map (weight id)).sum ∧
    (answers l).length = (l.map (weight (fun _ => 64))).sum ∧
    rateBlocks l = (l.map (weight sponge)).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons o l ih =>
    obtain ⟨u,v,rfl,size⟩ := ok o (List.mem_cons_self ..)
    obtain ⟨a,b,c,d⟩ := ih (fun e mem => ok e (List.mem_cons_of_mem _ mem))
    unfold sentBytes at b ⊢
    unfold answers at c ⊢
    unfold rateBlocks at d ⊢
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      WhirHonestNativeReplies.bytesOf,size,a,b,c,d,Nat.add_comm _ 1]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem HashCheck.pure (a : Option A) : HashCheck w (.pure a) := by
  intro o mem
  exact False.elim (List.not_mem_nil mem)

theorem one (x : Input) : HashCheck w (hash x) := by
  intro o mem
  change o ∈ [Observation.hash x (List.ofFn (InputIndexedOracle.block w x 0 64))] at mem
  exact ⟨_,_,List.mem_singleton.mp mem,List.length_ofFn⟩

theorem HashCheck.more {q : A → Check B} (ok : HashCheck w p)
    (rest : ∀ a, HashCheck w (q a)) : HashCheck w (next p q) := by
  unfold HashCheck WhirForkExecution.next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  intro o mem
  rcases List.mem_append.mp mem with hx|hy
  · exact ok o hx
  · cases h : (OracleProgram.run p (shared w)).run.1 with
    | none => rw [h] at hy; exact HashCheck.pure (w := w) (none : Option B) o hy
    | some x => rw [h] at hy; exact rest x o hy

theorem HashCheck.guard (ok : HashCheck w p) (c : Prop) [Decidable c] :
    HashCheck w (ensure c p) := by
  unfold ensure
  split
  · exact ok
  · exact HashCheck.pure _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionHashCheck
