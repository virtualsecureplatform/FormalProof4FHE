namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

open FormalProof4FHE.HasteBoots in
/-- Return the modeled streaming SHA-512 call result at the digest ABI. -/
def sha512UnixX86Updates (hasAvx2 : Bool) (chunks : List InputIndexedOracle.Input) :
    Result NativeRootMessage.Digest := do
  let digest ← sha512X86StreamDigest (sha512DispatchBlocks hasAvx2
    (sha512AsmBlocks (fun state block => ok (sha512AsmCompress state block)))) chunks
  ok (fun index => if inside : index.val < digest.length then digest[index.val] else 0)

open FormalProof4FHE.HasteBoots in
def sha512UnixX86Call (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (input : InputIndexedOracle.Input) : Result NativeRootMessage.Digest :=
  sha512UnixX86Updates hasAvx2 (partition input)

open FormalProof4FHE.HasteBoots in
theorem sha512_unix_x86_call_exact (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input) (input : InputIndexedOracle.Input) :
    sha512UnixX86Call hasAvx2 partition input = ok (sha512UnixX86Oracle hasAvx2 partition input) := by
  rw [sha512UnixX86Call, sha512UnixX86Updates, sha512_unix_x86_stream_digest_refines, bind_tc_ok]
  apply congrArg ok
  funext index
  simp only [sha512UnixX86Oracle, sha512_unix_x86_stream_digest_refines]

open FormalProof4FHE.HasteBoots in
theorem sha512_unix_x86_updates_exact (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (chunks : List InputIndexedOracle.Input) :
    sha512UnixX86Updates hasAvx2 chunks = ok (sha512UnixX86Oracle hasAvx2 partition chunks.flatten) := by
  rw [sha512UnixX86Updates, sha512_unix_x86_stream_digest_refines, bind_tc_ok]
  apply congrArg ok
  funext index
  simp only [sha512UnixX86Oracle, sha512_unix_x86_stream_digest_refines, complete]

end HasteBootsExtractedStatement
