module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecVerifier
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderProof

@[expose] public section
/-! Total agreement of the extracted decoder and the mathematical
wire codec on every byte string. A failure of the parser is always a
normal None return. Typed submissions keep their original raw limbs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Reader
open InputIndexedOracle (Byte)
open InputIndexedOracle renaming Input → Octets
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open TranscriptFrame (fromLittleEndian)
open Wire (Sextic)
open Wire.Replay
open Source.Code (Entry Path Total)

attribute [local irreducible] execute
open NativePrefixCodec (Codec product)
open NativePrefixCodec renaming vector → sequence

namespace Proof

theorem all (bs : Octets) :
    Done (seed ((sequence NativeByteCodec.digest).read bs)) 19 (output (Rust.parse bs)) := by
  dsimp only [Rust.parse,Rust.codec,NativePrefixCodec.transport,read_product]
  cases e : (sequence NativeByteCodec.digest).read bs with
  | none => exact no_roots.weaken (by decide)
  | some w =>
    obtain ⟨r,t⟩ := w
    dsimp only [Option.bind_some]
    have h := get_rounds r t
    cases f : (sequence Rust.roundCodec).read t with
    | none =>
      rw [f] at h
      exact (no_rounds r).after h (by decide)
    | some z =>
      obtain ⟨s,u⟩ := z
      dsimp only [Option.bind_some]
      rw [f] at h
      have k := h.trans (get_table r s u)
      cases g : (sequence Rust.scalar).read u with
      | none =>
        rw [g] at k
        exact (no_table r s).after k (by decide)
      | some p =>
        obtain ⟨a,b⟩ := p
        rw [g] at k
        cases b with
        | nil => exact (returned r s a).after k (by decide)
        | cons x xs =>
          simp only [Option.map_some,Option.bind_some,List.cons_ne_nil,↓reduceIte]
          exact (trailing r s a x xs).after k (by decide)

end Proof

theorem finished {m : VM} {p : Body} {e : Frame} {r : Option Rust.Proof}
    {bs : Octets} (h : e.has (Code.invoke m p 1 [blob bs] ()))
    (k : Total m p e 19 (Proof.output r)) :
    (Code.evaluate m p 20 [blob bs]).bind extract = some r := by
  obtain ⟨v,s,w,ok⟩ := k.use h
  rw [Code.evaluate,Code.eval,show 20 = 1+19 from rfl,Code.invoke_add,w]
  exact ok

theorem decode_eq (bs : Octets) : decode bs = some (Rust.parse bs) :=
  finished (Proof.enter bs) (Proof.all bs)

theorem decode_iff (bs : Octets) (q : Rust.Proof) :
    decode bs = some (some q) ↔ Rust.codec.read bs = some (q,[]) := by
  rw [decode_eq,Option.some.injEq,Rust.parse_iff]

theorem decode_encode (q : Rust.Proof) :
    decode (Rust.codec.encode q) = some (some q) := by
  rw [decode_eq,Rust.roundtrip]

theorem decode_trailing (q : Rust.Proof) (t : Octets) (h : t ≠ []) :
    decode (Rust.codec.encode q ++ t) = some none := by
  rw [decode_eq,Rust.trailing q t h]

def submission : Rust.InputProof → Option (Option Rust.Proof)
  | .vectors q => some (some q)
  | .encoded bs => decode bs

theorem submission_eq (arg : Rust.InputProof) :
    submission arg = some arg.fields := by
  cases arg with
  | vectors => rfl
  | encoded bs => exact decode_eq bs

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
