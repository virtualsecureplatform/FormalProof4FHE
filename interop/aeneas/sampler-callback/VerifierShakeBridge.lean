namespace v13_kernel
open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input World bytes)
open HasteBootsSamplerDiagnostic
noncomputable section

def verifierShakeEncode (input : Input) : List U8 :=
  input.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))

def verifierShakeFinalize (input : Input) : Fin 25 → U64 :=
  shake256ReferenceFinalize (verifierShakeEncode input)

def verifierShakeWorld : World :=
  shake256CoreWorld verifierShakeFinalize shake256KeccakPermute shake256RustRateByte (fun _ _ => 0)

/-- The buffered suffix and the permutation state belong to the same
input and stream position. -/
def VerifierShakeAt (reader : NativeShakeReader) (input : Input) (offset : Nat) : Prop :=
  reader.project.1 = bytes verifierShakeWorld input offset reader.project.1.length ∧
  reader.project.1.length < 136 ∧
  ∃ block, offset + reader.project.1.length = 136 * block ∧
    reader.project.2 = shake256CoreState shake256KeccakPermute (verifierShakeFinalize input) block

theorem verifierShakeStart (input : Input) :
    ∃ reader, shake256NativeFinalize (verifierShakeEncode input) = ok reader ∧
      VerifierShakeAt reader input 0 := by
  obtain ⟨reader, run, _⟩ := shake256_native_finalize_prefix_refines input
  have finalized := shake256_native_finalize_projection (verifierShakeEncode input)
  change shake256NativeFinalize (verifierShakeEncode input) = ok reader at run
  rw [run, shake256_finalize_input_exact] at finalized
  have project : reader.project = ([], verifierShakeFinalize input) := Result.ok.inj finalized
  refine ⟨reader, run, ?_⟩
  unfold VerifierShakeAt
  rw [project]
  exact ⟨rfl, show 0 < 136 by decide, 0, rfl, rfl⟩

theorem verifierShakeRead {reader : NativeShakeReader} {input : Input} {offset : Nat}
    (atPosition : VerifierShakeAt reader input offset) (count : Nat) :
    (shake256NativeRead reader count).1 = bytes verifierShakeWorld input offset count ∧
      VerifierShakeAt (shake256NativeRead reader count).2 input (offset + count) := by
  obtain ⟨cached, short, core⟩ := atPosition
  have next := shake256_read_many verifierShakeFinalize (fun _ _ => 0)
    input [count] offset reader.project cached short core
  have projected := shake256_native_read_projection reader count
  change ((shake256NativeRead reader count).1, (shake256NativeRead reader count).2.project) =
    shake256ReadBuffered reader.project count at projected
  have simplified : shake256ReadMany [count] reader.project =
      shake256ReadBuffered reader.project count := by
    simp [shake256ReadMany]
  rw [simplified, ← projected] at next
  simpa only [VerifierShakeAt, verifierShakeWorld, List.sum_cons, List.sum_nil, Nat.add_zero] using next

end
end v13_kernel
