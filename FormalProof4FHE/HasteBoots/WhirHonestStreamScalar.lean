module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCache
import all FormalProof4FHE.HasteBoots.WhirHonestShortScalar

@[expose] public section
/-! A scalar uses only its sampler stream and its consumed-byte receipt, regardless of retries. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamScalar
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirSharedMachine (shared)
open WhirHonestStreamCache (keys key)
open WhirForkExecution (Check next scalar)
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (cost)
noncomputable section

variable (w : World) {A B : Type}

def Bound (p : Program A) (m : ℕ) := (keys (run p (shared w)).run.2).card ≤ m

theorem ofCost {p : Program A} {m : ℕ} (h : cost p w ≤ m) : Bound w p m :=
  (List.toFinset_card_le ((run p (shared w)).run.2.map key)).trans (by rw [List.length_map]; exact h)

theorem pureCost (a : A) (n : ℕ) : Bound w (.pure a) n := ofCost w (Nat.zero_le _)

theorem bindCost {p : Program A} {f : A → Program B} {n m : ℕ}
    (l : Bound w p n) (r : ∀ a, Bound w (f a) m) :
    Bound w (OracleProgram.bind p f) (n+m) := by
  unfold Bound keys
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.map_append,List.toFinset_append]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add l (r _))

theorem seqCost {p : Check A} {f : A → Check B} {u v : ℕ}
    (h : Bound w p u) (g : ∀ x, Bound w (f x) v) : Bound w (next p f) (u+v) := by
  unfold next
  apply bindCost w h
  rintro (_|x)
  · exact pureCost ..
  · exact g x

private theorem field (fuel : ℕ) (tr : Transcript) (tag : Input) :
    Bound w (NativeFieldVector.request goldilocksModulus fuel tr tag 4) 2 := by
  let ph := (beginField tr tag goldilocksModulus 4).run.1
  let st := NativeFieldVector.initial ph 4
  let z := (NativeFieldVector.execute goldilocksModulus fuel st (shared w)).1
  let receiptKey := utf8 "HasteBoots consumed field bytes v1" ++ z.phase.consumed
  unfold Bound
  refine (Finset.card_le_card (t := {ph.pending.input,receiptKey}) ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  intro x hx
  obtain ⟨o,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  rw [NativeFieldVector.run_request] at mem
  change o ∈ [.start ph.pending.input] ++
    ((NativeFieldVector.execute goldilocksModulus fuel st (shared w)).2 ++
      (NativeFieldVector.finishExecute (shared w) z).2) at mem
  simp only [List.mem_append,List.mem_singleton] at mem
  rcases mem with rfl | hit | hit
  · exact Finset.mem_insert_self ..
  · obtain ⟨i,xs,rfl⟩ := NativeFieldObservationScope.execute_only _ _ _ _ o hit
    exact Finset.mem_insert_self ..
  · unfold NativeFieldVector.finishExecute at hit
    split at hit
    · simp only [finishField,NativeTranscript.receipt,ObservationReplay.run_bind,NativeTranscript.query,
        WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil,List.mem_cons,
        List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl <;> exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · cases hit

theorem scalarCost (pr : Digest) (fuel : ℕ) (tag pre : Input) :
    Bound w (scalar pr fuel tag pre) 2 := by
  unfold Bound
  rw [WhirHonestShortScalar.scalarLog]
  exact field w fuel (NativeExtensionRequest.prepare
    (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7) tag

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamScalar
