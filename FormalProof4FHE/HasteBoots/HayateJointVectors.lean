module
public import FormalProof4FHE.HasteBoots.HayateJointIssued
public import FormalProof4FHE.HasteBoots.HayateSwitchVecVerifier

@[expose] public section
/-! The projected PCS proof fields in Rust declaration order.
The authentication vectors are independent of the directory and of
the BatchFold dimensions until the verifier checks their lengths. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open NativePrefixCodec (product transport vector)
open NativeByteCodec (digest)

structure Opening where
  symbols : Vec Raw
  siblings : Vec Digest

structure Authentication where
  answers : Vec Sextic
  base : Vec Opening
  roots : Vec Digest
  extensions : Vec Round
  finalTable : Vec Sextic

abbrev TableIndex := Vec WhirProofBytes.Index

structure Descriptors where
  trees : Vec Digest
  slots : TableIndex
  sizes : TableIndex

abbrev Physical := Vec (Vec (Vec (Vec Raw)))

structure Proof where
  directory : Descriptors
  physical : Physical
  rounds : Vec (Sextic × Sextic)
  targets : Vec Sextic
  authentication : Authentication

def openingCodec : NativePrefixCodec.Codec Opening :=
  transport (product (vector WhirProofBytes.word) (vector digest))
    ⟨fun x => ⟨x.1,x.2⟩,fun x => (x.symbols,x.siblings),fun _ => rfl,fun _ => rfl⟩

def authCodec : NativePrefixCodec.Codec Authentication :=
  transport (product (vector Rust.scalar) (product (vector openingCodec) (product
    (vector digest) (product (vector Rust.roundCodec) (vector Rust.scalar)))))
    ⟨fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
     fun x => (x.answers,x.base,x.roots,x.extensions,x.finalTable),fun _ => rfl,fun _ => rfl⟩

def dirCodec : NativePrefixCodec.Codec Descriptors :=
  transport (product (vector digest)
    (product (vector WhirProofBytes.index) (vector WhirProofBytes.index)))
    ⟨fun x => ⟨x.1,x.2.1,x.2.2⟩,fun x => (x.trees,x.slots,x.sizes),fun _ => rfl,fun _ => rfl⟩

def physicalCodec := vector (vector (vector (vector WhirProofBytes.word)))

def codec : NativePrefixCodec.Codec Proof :=
  transport (product dirCodec (product physicalCodec
    (product (vector (product Rust.scalar Rust.scalar)) (product (vector Rust.scalar) authCodec))))
    ⟨fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
     fun x => (x.directory,x.physical,x.rounds,x.targets,x.authentication),fun _ => rfl,fun _ => rfl⟩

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

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
