module
import all FormalProof4FHE.HasteBoots.NativeGoldProfileWire
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.Wide' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.Wide

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.widen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.widen

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideEncode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideEncode

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.optional' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.optional

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.arrayFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.arrayFields

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.array4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.array4

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.backendFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.backendFields

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.ordinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.ordinal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.backendCodec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.backendCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.roleFields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.roleFields

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.roleCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.roleCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.specificationFields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.specificationFields

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.specificationCodec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.specificationCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.Profile' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.Profile

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profileFields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profileFields

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profileCodec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profileCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profile_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profile_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profile_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profile_injective

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.array_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.array_encode

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wide_narrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wide_narrow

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideCodec
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideEncode,
     ``FormalProof4FHE.HasteBoots.TranscriptFrame.fromLittleEndian,
     ``FormalProof4FHE.HasteBoots.NativePrefixCodec.usize]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profileCodec
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.specificationCodec,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.wideCodec,
     ``FormalProof4FHE.HasteBoots.NativeByteCodec.bytes]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.specificationCodec
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.array4,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.roleCodec,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.backendCodec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileWire.profile_injective
    [``FormalProof4FHE.HasteBoots.NativePrefixCodec.Codec.encode_injective]

namespace NativeGoldProfileWireCases
open FormalProof4FHE.HasteBoots
open NativeGoldProfileWire
private def wide : Wide := ⟨2^64,by decide⟩
example : wideCodec.encode wide = 254 :: (List.replicate 8 0 ++ [1] ++ List.replicate 7 0) := by decide +kernel
example : wideCodec.read (wideCodec.encode wide ++ [61,62]) = some (wide,[61,62]) := wideCodec.read_encode _ _
example : wideCodec.encode ⟨2^128-1,by decide⟩ = 254 :: List.replicate 16 255 := by decide +kernel
example : wideCodec.read (254 :: List.replicate 15 0) = none := by decide +kernel
example : (array4 NativePrefixCodec.usize).encode ![19,21,9,11] = [19,21,9,11] := by decide +kernel
example : (optional NativePrefixCodec.usize).encode (some 9) = [1,9] ∧
    (optional NativePrefixCodec.usize).encode none = [0] := by decide +kernel
example : backendCodec.encode .fragmentedPipfriVirtual = [4] := by decide +kernel
example : roleCodec.encode ⟨19,4,544,some 9,some 4⟩ = [19,4,251,32,2,1,9,1,4] := by decide +kernel
end NativeGoldProfileWireCases
