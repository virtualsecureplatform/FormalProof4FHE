module
public import FormalProof4FHE.HasteBoots.HayateSwitchMaterial

@[expose] public section
/-! Structural reader for the projected Rust proof. Bincode standard
uses a sequence prefix for an extension and for each Vec. The polynomial
pair and the two fixed byte arrays have no sequence prefix. Accept any
raw Goldilocks word and require complete consumption of the proof slice. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}

open NativePrefixCodec (product transport)
open NativeByteCodec (digest)
open NativePrefixCodec renaming vector → vec

abbrev Vec := NativePrefixCodec.Vector


structure Round where
  answers : Vec Sextic
  polys : Vec (Sextic × Sextic)
  symbols : Vec Raw
  siblings : Vec Digest

structure Proof where
  roots : Vec Digest
  rounds : Vec Round
  table : Vec Sextic

def scalar : NativePrefixCodec.Codec Sextic :=
  NativePrefixCodec.fixed WhirProofBytes.word 6 (by decide)

theorem scalar_bytes (x : Sextic) : scalar.encode x = [6] ++ pack x := rfl

def roundFields : (Vec Sextic × Vec (Sextic × Sextic) × Vec Raw × Vec Digest) ≃ Round where
  toFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩
  invFun r := (r.answers,r.polys,r.symbols,r.siblings)
  left_inv _ := rfl
  right_inv _ := rfl

def roundCodec : NativePrefixCodec.Codec Round :=
  transport (product (vec scalar) (product (vec (product scalar scalar))
    (product (vec WhirProofBytes.word) (vec digest)))) roundFields

def proofFields : (Vec Digest × Vec Round × Vec Sextic) ≃ Proof where
  toFun t := ⟨t.1,t.2.1,t.2.2⟩
  invFun r := (r.roots,r.rounds,r.table)
  left_inv _ := rfl
  right_inv _ := rfl

def codec : NativePrefixCodec.Codec Proof :=
  transport (product (vec digest) (product (vec roundCodec) (vec scalar))) proofFields

def parse (x : Bytes) := (codec.read x).bind fun r =>
  if r.2 = [] then some r.1 else none

theorem parse_iff (x : Bytes) (pf : Proof) :
    parse x = some pf ↔ codec.read x = some (pf,[]) := by
  constructor
  · intro h
    obtain ⟨⟨p,t⟩,read,eq⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at eq
    split at eq
    · rename_i ht
      obtain rfl := Option.some.inj eq
      rwa [ht] at read
    contradiction
  intro eq
  rw [parse,eq]
  rfl

theorem read_prefix (pf : Proof) (tail : Bytes) :
    codec.read (codec.encode pf ++ tail) = some (pf,tail) := codec.read_encode _ _

theorem roundtrip (pf : Proof) : parse (codec.encode pf) = some pf :=
  (parse_iff _ _).mpr (by simpa only [List.append_nil] using read_prefix pf [])

theorem trailing (pf : Proof) (tail : Bytes) (h : tail ≠ []) :
    parse (codec.encode pf ++ tail) = none := by
  simp only [parse,read_prefix,Option.bind_some,ite_eq_right h]

theorem strict (x : Bytes) (pf : Proof) :
    NativeExactCodec.read codec x = some pf ↔ parse x = some pf ∧ codec.encode pf = x := by
  rw [NativeExactCodec.read_iff]
  exact ⟨fun h => ⟨h ▸ roundtrip pf,h⟩,And.right⟩

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
