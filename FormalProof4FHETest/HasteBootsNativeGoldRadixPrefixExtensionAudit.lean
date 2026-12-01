module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all FormalProof4FHETest.HasteBootsNativeGoldRadixBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.config_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.config_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.payload_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.payload_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.termsFrom_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.termsFrom_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.relations_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.relations_size

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.config_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.payload_length
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.config_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.payload_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.termsFrom_length
    [``Option.bind_eq_some_iff,
     ``Option.map_eq_some_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.relations_size
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.termsFrom_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.relations_size,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.program,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.config_length,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.payload_length,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.termsFrom_length,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.relations_size,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "linear framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.config_length,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.payload_length,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.termsFrom_length,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.relations_size,``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "linear framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace RadixPrefixExtensionCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest world roots)
open NativeGoldRadixCases (input cfg)
private def parent := NativeTranscript.new (NativeTranscript.utf8 "radix framing audit") digest
private def fallback : NativeGoldRadixBinding.Bound := ⟨⟨0,0⟩,⟨[],by decide⟩,digest,digest,parent⟩
private def bound := (OracleProgram.run (NativeGoldRadixBinding.binding parent input) world).run.1.getD fallback
private theorem boundAt : (OracleProgram.run (NativeGoldRadixBinding.binding parent input) world).run.1 = some bound := by
  have success : (OracleProgram.run (NativeGoldRadixBinding.binding parent input) world).run.1.isSome = true := by decide +kernel
  cases found : (OracleProgram.run (NativeGoldRadixBinding.binding parent input) world).run.1 with
  | none => rw [found] at success; contradiction
  | some value => simp only [bound,found,Option.getD_some]
example : (OracleProgram.run (NativeGoldRadixBinding.binding parent input) world).run.1.isSome = true := by decide +kernel
example : (NativeGoldRadixBinding.payload input bound.borrowContext bound.helperContext bound.keys).length ≤ 8523 := by
  have size := NativeGoldRadixPrefixExtension.payload_length input bound.borrowContext bound.helperContext bound.keys
  have count : bound.keys.val.length = 9 := by decide +kernel
  omega
example : NativeTranscriptFraming.Framed bound.parent := by
  have framed := NativeTranscriptFraming.new (NativeTranscript.utf8 "radix framing audit") digest (by decide +kernel)
  exact NativeTranscriptFraming.of_extension framed (NativeGoldRadixPrefixExtension.binding parent input world bound boundAt)
example : ((TranscriptFrame.decodeAll bound.parent.input).getD []).length = 5 := by decide +kernel
example : ((TranscriptFrame.decodeAll (NativeGoldRadixConstruction.borrowFrame bound.parent (roots 9)).input).getD []).length = 6 := by decide +kernel
example : (NativeGoldRadixConstruction.relations cfg).map (fun relations => relations.val.map (fun relation => relation.val.length)) = some [9,1,1] := by decide +kernel
private def maximum : NativeGoldRadixBinding.Config := ⟨⟨2^32-1,by decide⟩,⟨2^64-1,by decide⟩,⟨2^64-1,by decide⟩⟩
example : (NativeGoldRadixBinding.configCodec.encode maximum).length = 23 := by decide +kernel
end RadixPrefixExtensionCases

end
