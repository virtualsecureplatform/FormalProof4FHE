import FormalProof4FHE.HasteBoots.WhirNativeFractionPublic
import FormalProof4FHE.HasteBoots.WhirNativeFractionFork
import FormalProof4FHE.HasteBoots.WhirRegisteredFork
import FormalProof4FHE.HasteBoots.WhirConcreteV13Profile

namespace PublicFixture
open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input)
open WhirConcreteV13Profile (profile)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open WhirHonestDecoderWire (Header front frame)
open NativeFieldRepresentation (GoldWord)

def vec {A : Type} {n : ℕ} (f : Fin n → A) (h : n < 2^64 := by decide) : Vector A :=
  ⟨List.ofFn f,by simpa only [List.length_ofFn] using h⟩

def digest (i : ℕ) : Digest := fun j => Fin.ofNat _ (i + j.val)

def header : Header := WhirNativeFractionPublic.standard
  (fun i => digest i.val) (fun i => digest (32+i.val))

def words (k n : ℕ) (h : k < 2^64 := by decide) : Vector GoldWord :=
  vec (fun i : Fin k => Fin.ofNat _ (n+i.val)) h

def body : WhirHonestDecoderWire.Body :=
  (⟨words 728 0,728,words 728 729,1457,words 728 1458,2186⟩,
   vec (fun i : Fin 17 => digest (64+i.val)),vec (fun i : Fin 2 => digest (85+i.val)),
   vec (fun i : Fin 4 => digest (81+i.val)),words 2048 3000)

def write (path : String) (bs : Input) : IO Unit :=
  IO.FS.writeBinFile path ⟨(bs.map fun b => UInt8.ofNat b.val).toArray⟩

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Expected an output directory")
  write (dir ++ "/public.bin") (TranscriptFrame.encodeMany (front header ++ [frame header body]))
  -- Use the very same sections as the arbitrary-field correspondence proof.
  write (dir ++ "/lead.bin") WhirNativeFractionPublic.lead
  write (dir ++ "/middle.bin") WhirNativeFractionPublic.middle
  write (dir ++ "/roles.bin") WhirNativeFractionPublic.roles
  let base : NativeTranscript.Transcript := ⟨[],digest 0⟩
  write (dir ++ "/scalar.bin")
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare base .scalar) 4 7).input

  write (dir ++ "/ask.bin") WhirRegisteredFork.ask
  write (dir ++ "/reply.bin") WhirRegisteredFork.reply
  write (dir ++ "/checkpoint.bin") WhirRegisteredFork.checkpoint
  write (dir ++ "/child.bin") (WhirRegisteredFork.lead profile)
  write (dir ++ "/identity.bin") WhirRegisteredFork.identity
  write (dir ++ "/receipt.bin") WhirRegisteredFork.receipt
  write (dir ++ "/lookup_aux.bin") WhirNativeFractionFork.upfront
  write (dir ++ "/lookup_mult.bin") WhirNativeFractionFork.commitment
  write (dir ++ "/lookup_empty.bin") WhirNativeFractionFork.counts
  write (dir ++ "/lookup_ask.bin") WhirNativeFractionFork.ask
  write (dir ++ "/lookup_child.bin") (WhirNativeFractionFork.lead profile)

end PublicFixture

def main := PublicFixture.main
