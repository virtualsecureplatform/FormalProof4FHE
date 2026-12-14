import FormalProof4FHE.HasteBoots.WhirStageWire

open FormalProof4FHE.HasteBoots
open InputIndexedOracle NativeTranscript WhirStageWire

def shape : Shape where
  stages := 2
  tables i := if i.val = 0 then 2 else 1
  queries i := if i.val = 0 then 2 else 1
  cells i j := if i.val = 0 then (if j.val = 0 then 4 else 8) else 251
  missing := 2
  counts j := if j.val = 0 then 2 else 0

def expectedRows : (rows shape).Val := fun i j q k =>
  let start := if i.val = 0 then 1 + 16*j.val + 8*q.val else 0x1020304050607000
  ⟨(start + k.val) % 2^64, Nat.mod_lt _ (by decide)⟩

def expectedCross : (crosses shape).Val := fun _ q j =>
  ⟨(100*(q.val+1)+j.val) % 2^64, Nat.mod_lt _ (by decide)⟩

def checkFrame (c : Codec) (tag : Input) (v : c.Val) (xs : Input) : IO Unit := do
  let some data := parseFrame c tag xs | throw (IO.userError "frame rejected")
  unless c.write data == c.write v do throw (IO.userError "decoded values differ")
  for bad in [xs.dropLast, xs ++ [0], xs.set 0 2, xs.set 1 0, xs.set 9 0,
      xs.set (9+tag.length) 0, xs.set (17+tag.length) 0] do
    if (parseFrame c tag bad).isSome then throw (IO.userError "malformed frame accepted")

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a captured SHAKE input")
  let bytes ← IO.FS.readBinFile file
  let input : Input := bytes.data.toList.map (fun x => x.toBitVec.toFin)
  let header := (new (utf8 "stage wire") (fun _ => 7)).input
  let suffix := TranscriptFrame.encode ⟨2,utf8 "probe",TranscriptFrame.littleEndian 8 8⟩
  let r := rowFrame shape expectedRows
  let s := crossFrame shape expectedCross
  unless input == header ++ r ++ s ++ suffix do throw (IO.userError "Rust and Lean SHAKE inputs differ")
  let frames := input.drop header.length
  let rs := frames.take r.length
  let cs := (frames.drop r.length).take s.length
  checkFrame (rows shape) rowTag expectedRows rs
  checkFrame (crosses shape) crossTag expectedCross cs
  -- The second stage's first cell count is 251 (header fb fb 00).
  let wide := rs.length - 251*8 - 3
  if (parseFrame (rows shape) rowTag (rs.set wide 250)).isSome then
    throw (IO.userError "incorrect nested length accepted")
  if (parseFrame (crosses shape) crossTag (cs.set (19+crossTag.length) 3)).isSome then
    throw (IO.userError "incorrect quartic degree accepted")
  IO.println s!"LiftWHIR stage frames matched {input.length} SHAKE input bytes"
