module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderRound

@[expose] public section
/-! A round returns the exact four decoded vectors and suffix, or
propagates the first failed vector read through the Rust drop blocks. -/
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

namespace Round

theorem no_fields : Done (seed none) 5 (post readRound none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem no_pairs (a : Fields) : Done (polys a none) 7 (post readRound none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem no_symbols (a : Fields) (p : Pairs) :
    Done (opened a p none) 9 (post readRound none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem no_digests (a : Fields) (p : Pairs) (s : Symbols) :
    Done (path a p s none) 10 (post readRound none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem returned (a : Fields) (p : Pairs) (s : Symbols) (d : Hashes) (t : Octets) :
    Done (path a p s (some (d,t))) 4 (post readRound (some (⟨a,p,s,d⟩,t))) := by
  intro b
  refine ⟨_,(),rfl,?_⟩
  let r : Rust.Round := ⟨a,p,s,d⟩
  change (readRound (putRound r)).bind (fun x => some (some (x,t))) = _
  rw [read_round]
  rfl

end Round

theorem read_product {Y : Type} (a : Codec X) (b : Codec Y) (bs : Octets) :
    (product a b).read bs = (a.read bs).bind (fun x =>
      (b.read x.2).map fun y => ((x.1,y.1),y.2)) := rfl

theorem round_eq (bs : Octets) :
    roundItem.run bs = some (Rust.roundCodec.read bs) := by
  apply total (n := 1) (k := 22) (get := readRound) (Round.enter bs)
  dsimp only [Rust.roundCodec,NativePrefixCodec.transport,read_product]
  cases e : (sequence Rust.scalar).read bs with
  | none => exact Round.no_fields.weaken (by decide)
  | some r =>
    obtain ⟨a,t⟩ := r
    dsimp only [Option.bind_some]
    have h := Round.get_pairs a t
    cases f : (sequence (product Rust.scalar Rust.scalar)).read t with
    | none =>
      rw [f] at h
      exact (Round.no_pairs a).after h (by decide)
    | some w =>
      obtain ⟨p,u⟩ := w
      rw [f] at h
      dsimp only [Option.bind_some]
      have h' := h.trans (Round.get_symbols a p u)
      cases g : (sequence WhirProofBytes.word).read u with
      | none =>
        rw [g] at h'
        exact (Round.no_symbols a p).after h' (by decide)
      | some z =>
        obtain ⟨s,v⟩ := z
        rw [g] at h'
        dsimp only [Option.bind_some]
        have k := h'.trans (Round.get_digests a p s v)
        cases l : (sequence NativeByteCodec.digest).read v with
        | none =>
          rw [l] at k
          exact (Round.no_digests a p s).after k (by decide)
        | some q =>
          obtain ⟨d,t'⟩ := q
          rw [l] at k
          exact (Round.returned a p s d t').after k (by decide)

theorem round_agrees : Agrees roundItem Rust.roundCodec := ⟨read_round,round_eq⟩

def rounds := vector .rounds roundItem

theorem rounds_agree : Agrees rounds (sequence Rust.roundCodec) :=
  vector_agrees .rounds round_agrees

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
