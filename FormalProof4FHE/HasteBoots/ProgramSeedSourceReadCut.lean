module
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
public import FormalProof4FHE.HasteBoots.NativeForkAncestry
@[expose] public section

/-! Executed source ancestry reaches the actual first positive read's
causal owner cut, outside the existing seed-order event. The containing
program may include earlier adversarial off-path or partial reads. -/
namespace FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut
open InputIndexedOracle (Input World)
open NativeCanonicalLookupWire (Source)
open NativeRootMessage (Digest)
open NativeSeedAncestry (Realized Fact Keys)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem resolved {A : Type} (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    {parent : Input} {index : ℕ} {fact : Fact}
    (realized : Realized world (run program world).run.2 parent index fact)
    (quoted : NativeChildSeedView.quote input = some (InputIndexedOracle.block world parent 0 64))
    (key : Source) (member : key ∈ Keys input fact) :
    key ∈ ProgramSourceReadCut.sourceKeys (runPrefix first.position program world).run.2 input ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  by_cases safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world
  · left
    have nonempty : InputIndexedOracle.bytes world input first.offset first.count ≠ [] := by
      exact List.ne_nil_of_length_pos (by simpa only [InputIndexedOracle.bytes_length] using first.positive)
    have candidate : NativeChildSeedView.candidate
        (.output input first.offset (InputIndexedOracle.bytes world input first.offset first.count)) =
        some (InputIndexedOracle.block world parent 0 64) := by
      simp only [NativeChildSeedView.candidate,ite_eq_right nonempty,quoted]
    have known := NativeForkAncestry.program_before_quote program world safe realized first.position _ first.outputAt candidate
    rw [← first.history] at known
    exact NativeSeedAncestry.known_resolves world _ parent fact known
      ((OracleProgram.prefix_replay first.position program).truthful world) input quoted key member
  · exact Or.inr (not_not.mp safe)

theorem entries {A : Type} (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    {parent : Input} {index : ℕ} {fact : Fact}
    (realized : Realized world (run program world).run.2 parent index fact)
    (quoted : NativeChildSeedView.quote input = some (InputIndexedOracle.block world parent 0 64))
    (key : Source) (member : key ∈ Keys input fact) :
    (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
        ProgramSourceReadCut.entries program first.position world ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  rcases resolved program world input first realized quoted key member with registered | bad
  · left
    rw [ProgramSourceReadCut.first_entries first]
    exact List.mem_map.mpr ⟨key,registered,rfl⟩
  · exact Or.inr bad

theorem owner {A : Type} (dummy : Digest) (program : Program A) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    {parent : Input} {index : ℕ} {fact : Fact}
    (realized : Realized world (run program world).run.2 parent index fact)
    (quoted : NativeChildSeedView.quote input = some (InputIndexedOracle.block world parent 0 64))
    (key : Source) (member : key ∈ Keys input fact) :
    ((key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
        ProgramSourceReadCut.entries program first.position world ∧
      SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
        SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  rcases entries program world input first realized quoted key member with registered | bad
  · have stable := ProgramSourceReadCut.first_logs dummy first
      (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) registered
    exact Or.inl ⟨registered,stable⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut
