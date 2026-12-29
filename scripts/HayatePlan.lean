import FormalProof4FHE.HasteBoots.HayateDrawPlan
import FormalProof4FHE.HasteBoots.HayateStageOrder
import FormalProof4FHE.HasteBoots.HayateProfileHeader
import FormalProof4FHE.HasteBoots.HayateWireBytes

/-! Export a PQ128 schedule for the HasteBoots transcript audit.
Each line gives the degree, base coefficient count and ASCII label.
A zero degree denotes a byte request with the byte count in column two. -/

open FormalProof4FHE.HasteBoots
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)

/-! The suite also exports table order, query count and transform bits.
Period zero gives distinct roots. Periods one and seven exercise
coalescing on the direct path and preservation on stacked paths. -/
def openings : IO Unit := do
  IO.println "--openings--"
  for k in [1,2,3,1024] do
    for (layout, v) in [(16,HayateLocations.Version.fused),(17,.prefixed)] do
      for lift in [true,false] do
        for period in [0,1,7] do
          let root := fun i : Nat => if period == 0 then i else i % period
          let same := fun i j => root i == root j
          let rows := if lift then HayateStageOrder.rotation v k same
            else HayateStageOrder.switching v k same
          IO.println s!"opening {layout} {k} {lift} {period}"
          for r in rows do
            let tables := String.intercalate " " (r.tables.map toString)
            IO.println s!"{r.transform} {r.queries} {tables}"
          IO.println "."

/-- Byte-for-byte comparison against native serde for the eight hash inputs. -/
def parameters : IO Unit := do
  IO.println "--parameters--"
  for prof in [Protocol16BlowupProfile.b2_unitCol,.b4_unitCol,.b8_unitCol] do
    for data in HayateParameterBytes.inputs prof do
      IO.println (String.intercalate " " (data.map fun b => toString b.val))

/-- Query the typed parent directly after initialization. The caller
fills the 64-byte identifier at the printed offset. -/
def parents : IO Unit := do
  IO.println "--parents--"
  for prof in [Protocol16BlowupProfile.b2_unitCol,.b4_unitCol,.b8_unitCol] do
    let xs := HayateProfileHeader.header prof 0
    let offset := (TranscriptFrame.encodeMany (xs.take 3)).length - 64
    let probe := NativeTranscript.requestInput (HayateProfileHeader.start prof 0)
      (NativeTranscript.utf8 "profile header probe") 8
    IO.println (s!"{offset} " ++ String.intercalate " " (probe.map fun b => toString b.val))

/-- The second NAND reuses the first gate and the program input.
An output may be selected more than once. -/
def wires : IO Unit := do
  let c := fun a : WhirMultiProof.Raw => ((fun _ : Fin 728 => a),a+1)
  let p : HayateWireSelectors.Program 1 2 2 :=
    ⟨fun _ => c 1, fun j => ((j.val == 1,0),(false,0)), fun _ => 1, fun _ => c 3⟩
  let w := fun j : Fin 2 => if j.val = 0 then c 2 else c 3
  let codec := HayateWireBytes.pair (i := 1) (k := 2) (o := 2)
    (by decide) (by decide) (by decide)
  let data := codec.encode (p,w)
  let some (a,b) := NativeExactCodec.read codec data | throw (IO.userError "wired decoding")
  let invalid := [
    {a with gates := fun _ => ((true,0),(false,0))},
    {a with gates := fun _ => ((true,1),(false,0))},
    {a with gates := fun _ => ((false,1),(false,0))},
    {a with indices := fun _ => 2},
    {a with indices := fun _ => 0}]
  unless a.check b && !(invalid.any fun t => t.check b) do
    throw (IO.userError "invalid wire selection")
  IO.println "--wires--"
  IO.println (String.intercalate " " (data.map fun x => toString x.val))

def main (args : List String) : IO Unit := do
  if args == ["--parameters"] then return ← parameters
  if args == ["--suite"] then
    for (blowup, prof) in [(2,Protocol16BlowupProfile.b2_unitCol),(4,.b4_unitCol),(8,.b8_unitCol)] do
      for k in [1,2,3,1024] do
        for pre in [false,true] do
          IO.println s!"layout {if pre then 17 else 16} {blowup} {k}"
          for e in HayateDrawPlan.requests pre k prof do
            IO.println e.line
          IO.println "."
    parameters
    parents
    wires
    openings
    return
  let [layout,blowup,count] := args
    | throw (IO.userError "expected layout, blowup and gate count")
  let pre ← match layout with
    | "16" => pure false
    | "17" => pure true
    | _ => throw (IO.userError "layout must be 16 or 17")
  let prof : Protocol16BlowupProfile ← match blowup with
    | "2" => pure .b2_unitCol
    | "4" => pure .b4_unitCol
    | "8" => pure .b8_unitCol
    | _ => throw (IO.userError "blowup must be 2, 4 or 8")
  let some gates := count.toNat? | throw (IO.userError "expected a gate count")
  unless 1 ≤ gates && gates ≤ 1024 do
    throw (IO.userError "gate count must be between 1 and 1024")
  for entry in HayateDrawPlan.requests pre gates prof do
    IO.println entry.line
