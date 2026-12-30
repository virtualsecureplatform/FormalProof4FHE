module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitSize
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitHash
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeScalar

@[expose] public section
/-! The scalar Merkle node method hashes its six-byte header and both
digests in left-to-right order. The three updates go through the
extracted hasher and the Digest512 view. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Node
open WhirMultiProof (node)
open TranscriptFrame (littleEndian)

def asByte : V → Byte
  | .word n => Fin.ofNat 256 n
  | _ => 0

def readBytes (f : Store) : ℕ → ℕ → Bytes
  | _,0 => []
  | i,n+1 => asByte (f i) :: readBytes f (i+1) n

def message : V → Option Bytes
  | .vector n g => some (readBytes g 0 n)
  | .custom (.bytes xs) => some xs
  | _ => none

def asDigest (v : V) : Option Digest :=
  match v.field 0 with
  | .custom (.digest d) => some d
  | _ => none

def little (n i : ℕ) : V := .vector n fun k =>
  .word (((littleEndian n i)[k]?.getD 0).val)

def scalarCalls (H : Hash) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 192,[] => Shake.start.map fun s => (bytes s,m)
  | 450,[.word i] => some (little 4 i,m)
  | 52,[v] => do
    let d ← asDigest v
    let xs ← Shake.view d
    pure (bytes xs,m)
  | 142,[.ptr k,v] => do
    let .custom (.bytes buf) := m.slots k | none
    let xs ← message v
    let out ← Shake.append buf xs
    pure (.empty,m.write k (bytes out))
  | 145,[.ptr k] => do
    let .custom (.bytes buf) := m.slots k | none
    let (d,next,_) ← Shake.finish H buf
    pure (digest d,m.write k (bytes next))
  | _,_ => none

def scalar (H : Hash) (l i : ℕ) (a b : V) :=
  Code.evaluate ⟨globals,scalarCalls H⟩ Code.treeScalar 14 [.word l,.word i,a,b]

theorem scalar_eq (H : Hash) (l i : ℕ) (a b : Digest) :
    scalar H l i (digest a) (digest b) = some (digest (H (node l i (a,b)))) := by
  let header : Bytes := [1,⟨l%256,by omega⟩] ++ (littleEndian 4 i).map (fun b => Fin.ofNat 256 b.val)
  change some (digest (H ((([] ++ header) ++ List.ofFn a) ++ List.ofFn b))) = _
  have byte (b : Byte) : Fin.ofNat 256 b.val = b := by
    exact Fin.ext (Nat.mod_eq_of_lt b.isLt)
  simp only [byte,List.map_id_fun',id_eq,List.nil_append,List.append_assoc,node,NativeRootMessage.payload,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,header]

end Node

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
