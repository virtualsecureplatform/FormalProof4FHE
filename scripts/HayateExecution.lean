import FormalProof4FHE.HasteBoots.HayateWiredJournal

/-! Check the binary journal from an instrumented native verification. -/

open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input)
open HayateExecutionJournal (Call Raw read encode charged parameters trees hashes)

private def rejected (label : String) (input : Input) : IO Unit := do
  if (read input).isSome then
    throw (IO.userError s!"accepted changed {label}")

private def selfTest (packet : Raw) : IO Unit := do
  let (fixture, calls, params, setup, pcs) := packet
  let smaller : NativePrefixCodec.Vector Call :=
    ⟨calls.val.drop 1,by rw [List.length_drop]; exact (Nat.sub_le ..).trans_lt calls.property⟩
  rejected "missing reader" (encode (fixture,smaller,params,setup,pcs))
  let withoutReceipts : NativePrefixCodec.Vector Call :=
    ⟨calls.val.filter (fun c => !HayateExecutionJournal.receipt c),
      (List.length_filter_le ..).trans_lt calls.property⟩
  rejected "missing receipts" (encode (fixture,withoutReceipts,params,setup,pcs))
  rejected "wrong setup count" (encode (fixture,calls,params,0,pcs))
  rejected "excess PCS calls" (encode (fixture,calls,params,setup,2^40))
  rejected "trailing bytes" (encode packet ++ [0])
  rejected "truncated input" (encode packet).dropLast
  IO.println "rejected six altered journals"

def main (args : List String) : IO Unit := do
  let test := args.contains "--self-test"
  let wired := args.contains "--wired"
  let files := args.filter fun arg => arg != "--self-test" && arg != "--wired"
  if files.isEmpty then throw (IO.userError "expected verifier journal paths")
  for file in files do
    let data ← IO.FS.readBinFile file
    let bytes := data.data.toList.map UInt8.toFin
    let some (raw,r) := read bytes
      | throw (IO.userError s!"{file} contains an invalid HayateRun1 journal")
    if wired then
      let selectors ← IO.FS.readBinFile (file ++ ".wires")
      let wireBytes := selectors.data.toList.map UInt8.toFin
      let some ⟨wireRaw,program,gates⟩ := HayateWiredJournal.read r wireBytes
        | throw (IO.userError s!"{file} has inconsistent public wire selectors or gate outputs")
      if test then
        if (HayateWiredJournal.read r (wireBytes ++ [0])).isSome then
          throw (IO.userError "accepted extra bytes after the wired program")
        let first : Fin r.raw.1.count := ⟨0,r.raw.1.positive⟩
        let bad := {program with gates := fun i =>
          if i = first then ((true,0),(program.gates i).2) else program.gates i}
        let altered := (HayateWiredJournal.wireCodec wireRaw r).encode (bad,gates)
        let body : HayateFixtureWire.Blob ←
          if h : altered.length < 2^64 then pure ⟨altered,h⟩
          else throw (IO.userError "altered program length exceeds wire format")
        let blob := HayateWiredJournal.codec.encode (wireRaw.1,wireRaw.2.1,body)
        if (HayateWiredJournal.read r blob).isSome then
          throw (IO.userError "accepted a gate that depends on its own output")
        IO.println "rejected altered wired journals"
    IO.println s!"{file} checked gates={r.raw.1.count} readers={raw.2.1.val.length} setup={parameters raw + trees raw} pcs={hashes raw} charged={charged raw}"
    if test then selfTest raw
