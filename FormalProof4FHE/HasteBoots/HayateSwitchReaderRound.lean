module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderListResult
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeReaderOuter

@[expose] public section
/-! The four vectors in a Rust round are followed by a borrowed
suffix. Reconstruct the nested opening and authentication path in
the field order checked against the verifier input. -/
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

abbrev Fields := Rust.Vec Sextic
abbrev Pairs := Rust.Vec Pair
abbrev Symbols := Rust.Vec GoldWord
abbrev Hashes := Rust.Vec Digest

def digests := vector .digests hashItem
def symbols := vector .words wordItem
def pairs := vector .pairs pairItem
def fields := vector .fields fieldItem

theorem digests_agree : Agrees digests (sequence NativeByteCodec.digest) :=
  vector_agrees .digests hash_agrees

theorem symbols_agree : Agrees symbols (sequence WhirProofBytes.word) :=
  vector_agrees .words word_agrees

theorem pairs_agree : Agrees pairs (sequence (product Rust.scalar Rust.scalar)) :=
  vector_agrees .pairs pair_agrees

theorem fields_agree : Agrees fields (sequence Rust.scalar) :=
  vector_agrees .fields field_agrees

def triple (a b c : V) : V := .data 0 fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else .empty

def putRound (r : Rust.Round) : V :=
  triple (fields.put r.answers) (pairs.put r.polys)
    (.pair (symbols.put r.symbols) (.pair (digests.put r.siblings) .empty))

def readRound (v : V) : Option Rust.Round := do
  let a ← fields.get (v.field 0)
  let p ← pairs.get (v.field 1)
  let s ← symbols.get ((v.field 2).field 0)
  let d ← digests.get (((v.field 2).field 1).field 0)
  return ⟨a,p,s,d⟩

theorem read_round (r : Rust.Round) : readRound (putRound r) = some r := by
  change (do
    let a ← fields.get (fields.put r.answers)
    let p ← pairs.get (pairs.put r.polys)
    let s ← symbols.get (symbols.put r.symbols)
    let d ← digests.get (digests.put r.siblings)
    return (⟨a,p,s,d⟩ : Rust.Round)) = _
  rw [fields_agree.inverse,pairs_agree.inverse,symbols_agree.inverse,digests_agree.inverse]
  rfl

def load (item : Item X) (bs : Octets) := runOn item.run item.put bs

theorem load_eq {c : Codec X} {item : Item X} (ok : Agrees item c) (bs : Octets) :
    load item bs = some (packed item.put (c.read bs)) := by
  rw [load,runOn,ok.correct]
  rfl

abbrev Access := {Y : Type} → Item Y → Octets → Option V

def roundCall (access : Access) : ℕ → List V → Option V
  | 6,[.custom (.bytes bs)] => access fields bs
  | 56,[.custom (.bytes bs)] => access pairs bs
  | 58,[.custom (.bytes bs)] => access symbols bs
  | 1,[.custom (.bytes bs)] => access digests bs
  | 7,[x] | 57,[x] | 59,[x] | 2,[x] => branch x
  | 55,[_] => some .absent
  | _,_ => none

def machine (access : Access) := Code.plain (roundCall access)
def roundVM := machine (@load)

def roundItem : Item Rust.Round :=
  ⟨putRound,readRound,execute roundVM Code.readerRound 23 readRound⟩

namespace Round
abbrev body := Code.readerRound
abbrev PathTo := Path roundVM body
abbrev Done := Total roundVM body

def seed (r : ReplyOf Fields) : Frame := ⟨2,[(6,packed fields.put r)],()⟩

theorem enter (bs : Octets) :
    (seed ((sequence Rust.scalar).read bs)).has (Code.invoke roundVM body 1 [blob bs] ()) := by
  have call (access : Access) : Code.invoke (machine access) body 1 [blob bs] () =
      Code.resume 6 2 ((access fields bs).map (·,Code.before (machine access) body 0 [blob bs] ())) := rfl
  rw [show roundVM = machine (@load) from rfl,call]
  rw [load_eq fields_agree]
  exact ⟨rfl,rfl,rfl,trivial⟩

def polys (a : Fields) (r : ReplyOf Pairs) : Frame :=
  ⟨12,[(2,fields.put a),(16,packed pairs.put r)],()⟩

theorem get_pairs (a : Fields) (bs : Octets) :
    PathTo (seed (some (a,bs))) 4
      (polys a ((sequence (product Rust.scalar Rust.scalar)).read bs)) := by
  intro b
  have call (access : Access) : (machine access).run body ((seed (some (a,bs))).start b) 4 =
      Code.resume 16 12 ((access pairs bs).map (·,(seed (some (a,bs))).before (machine access) body b 3)) := rfl
  rw [show roundVM = machine (@load) from rfl,call]
  rw [load_eq pairs_agree]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

def opened (a : Fields) (p : Pairs) (r : ReplyOf Symbols) : Frame :=
  ⟨22,[(2,fields.put a),(12,pairs.put p),(26,packed symbols.put r)],()⟩

theorem get_symbols (a : Fields) (p : Pairs) (bs : Octets) :
    PathTo (polys a (some (p,bs))) 4 (opened a p ((sequence WhirProofBytes.word).read bs)) := by
  intro b
  have call (access : Access) : (machine access).run body ((polys a (some (p,bs))).start b) 4 =
      Code.resume 26 22 ((access symbols bs).map (·,(polys a (some (p,bs))).before (machine access) body b 3)) := rfl
  rw [show roundVM = machine (@load) from rfl,call]
  rw [load_eq symbols_agree]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def path (a : Fields) (p : Pairs) (s : Symbols) (r : ReplyOf Hashes) : Frame :=
  ⟨34,[(2,fields.put a),(12,pairs.put p),(22,symbols.put s),(36,packed digests.put r)],()⟩

theorem get_digests (a : Fields) (p : Pairs) (s : Symbols) (bs : Octets) :
    PathTo (opened a p (some (s,bs))) 4
      (path a p s ((sequence NativeByteCodec.digest).read bs)) := by
  intro b
  have call (access : Access) : (machine access).run body ((opened a p (some (s,bs))).start b) 4 =
      Code.resume 36 34 ((access digests bs).map (·,(opened a p (some (s,bs))).before (machine access) body b 3)) := rfl
  rw [show roundVM = machine (@load) from rfl,call]
  rw [load_eq digests_agree]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Round

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
