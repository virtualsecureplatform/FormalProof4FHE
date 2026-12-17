import FormalProof4FHE.HasteBoots.WhirHonestDecoderPrefix

open FormalProof4FHE.HasteBoots
open WhirHonestDecoderWire
open WhirHonestDecoderParent (parse)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input Byte)
open NativeTranscript (utf8)
open NativePrefixCodec (Vector)

def d (b : Byte) : Digest := fun _ => b
def copies (b : Byte) (n : ℕ) (h : n < 2^64 := by decide) : Roots :=
  ⟨List.replicate n (d b),by simpa using h⟩

def header : Header :=
  ⟨WhirHonestDecoderPrefix.preamble (d 42) ⟨2,by decide,[7,8],.shake⟩,
    ⟨⟨4,2,8,16,1,3⟩,⟨copies 11 2,d 12,4,2,8⟩,⟨⟨4,2,16,3⟩,d 13,copies 14 1⟩⟩,
    copies 15 17,by decide,2⟩

def body : Body :=
  (⟨⟨[0,250],by decide⟩,251,⟨[65535,65536],by decide⟩,4294967296,
    ⟨[7,8],by decide⟩,0xffffffff00000000⟩,
    copies 16 5,copies 17 2,copies 18 4,⟨List.replicate 8 19,by decide⟩)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the native fixture path")
  let bytes ← IO.FS.readBinFile file
  let stream : Input := bytes.data.toList.map (fun b => b.toFin)
  let some a := parse (d 42) stream | throw (IO.userError "parent rejected")
  unless a.fields = (251,65536,9,d 20,d 21,d 22,d 23) do
    throw (IO.userError "incorrect auxiliary finish")
  unless (extract header a.prior).map codec.encode = some (codec.encode body) do
    throw (IO.userError "statement or source mismatch")
  for bad in [stream.dropLast,stream ++ [0],stream.set (stream.length - 8) 32] do
    if (parse (d 42) bad).isSome then throw (IO.userError "accepted malformed fork")
  let f := frame header body
  let pre := front header
  let badCount : Body := (body.1,copies 16 4,body.2.2)
  for bad in [pre ++ [frame header badCount],pre ++ [{f with message := f.message ++ [0]}],
      pre ++ [{f with message := f.message.set 0 12}],pre ++ [marker,f],
      a.prior.set 2 ⟨0,utf8 "trusted profile",List.ofFn (d 43)⟩] do
    if (extract header bad).isSome then throw (IO.userError "accepted malformed binding")
  IO.println s!"Matched {stream.length} Rust parent bytes and rejected eight malformed variants."
