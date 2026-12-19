module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMeter

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionWords
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
noncomputable section
open WhirNativeFractionMeter (Log start starts input absorbed rate blocks answers Allowed Valid Traffic)
open NativeFieldVector (State advance execute)
open CanonicalTranscriptSampler (executePrefix)
open NativeTranscript (FieldPhase)

def Words (l : Log) := ∀ e ∈ l, ∃ x off b, e = .output x off b ∧ b.length = 8

private theorem trial (s : State) (w : World) :
    let t := executePrefix goldilocksModulus 1 s.phase w
    let next := advance goldilocksModulus s t.1
    t.2.length = 1 ∧ Words t.2 ∧
      next.phase.consumed.length = s.phase.consumed.length + 8 ∧
      s.remaining ≤ next.remaining + 1 := by
  have len : CanonicalByteSampler.byteCount goldilocksModulus = 8 := by decide +kernel
  simp only [executePrefix,NativeTranscript.drawField,WriterT.run_mk,len]
  split <;> simp only [CanonicalTranscriptSampler.completed,CanonicalTranscriptSampler.paused,
    CanonicalTranscriptSampler.prepend,advance,List.append_nil,List.length_cons,List.length_nil,
    List.length_append,InputIndexedOracle.bytes_length]
  all_goals
    refine ⟨trivial,?_,trivial,by omega⟩
    intro e h
    rw [List.mem_singleton] at h
    exact ⟨_,_,_,h,InputIndexedOracle.bytes_length ..⟩

theorem collected (fuel : ℕ) (s : State) (w : World) :
    let r := execute goldilocksModulus fuel s w
    Words r.2 ∧ r.2.length ≤ fuel ∧
      s.remaining ≤ r.1.remaining + r.2.length ∧
      r.1.phase.consumed.length = s.phase.consumed.length + 8*r.2.length := by
  induction fuel generalizing s with
  | zero => simp [execute,Words]
  | succ n ih =>
    rw [execute]
    split
    · simp [Words]
    let t := executePrefix goldilocksModulus 1 s.phase w
    let next := advance goldilocksModulus s t.1
    obtain ⟨len,word,consumed,count⟩ := trial s w
    obtain ⟨tail,bound,low,read⟩ := ih next
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · intro e mem
      exact (List.mem_append.mp mem).elim (word e) (tail e)
    all_goals rw [List.length_append,len]; unfold next t at *; omega

theorem counts (l : Log) (ok : Words l) :
    Valid l ∧ starts l = 0 ∧ absorbed l = 0 ∧ (answers l).length = 8*l.length := by
  induction l with
  | nil => exact ⟨by simp [Valid],rfl,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨valid,opened,used,read⟩ := ih (fun x mem => ok x (List.mem_cons_of_mem e mem))
    obtain ⟨x,off,b,rfl,len⟩ := ok e List.mem_cons_self
    refine ⟨?_,(Nat.zero_add _).trans opened,(Nat.zero_add _).trans used,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|h
      · exact Or.inl len
      exact valid i h
    · change (b ++ answers es).length = _
      rw [List.length_append,len,read,List.length_cons]
      omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionWords
