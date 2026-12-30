module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderRoundResult

@[expose] public section
/-! The top-level reader checks full consumption before returning
Some(Proof). Its three Vec calls use the decoded suffixes, including
on empty inputs, without requiring canonical length prefixes. -/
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

abbrev Rounds := Rust.Vec Rust.Round

def putProof (q : Rust.Proof) : V :=
  triple (digests.put q.roots) (rounds.put q.rounds) (fields.put q.table)

def readProof (v : V) : Option Rust.Proof := do
  let r ← digests.get (v.field 0)
  let s ← rounds.get (v.field 1)
  let t ← fields.get (v.field 2)
  return ⟨r,s,t⟩

theorem read_proof (q : Rust.Proof) : readProof (putProof q) = some q := by
  change (do
    let r ← digests.get (digests.put q.roots)
    let s ← rounds.get (rounds.put q.rounds)
    let t ← fields.get (fields.put q.table)
    return (⟨r,s,t⟩ : Rust.Proof)) = _
  rw [digests_agree.inverse,rounds_agree.inverse,fields_agree.inverse]
  rfl

def extract : V → Option (Option Rust.Proof)
  | .data 0 _ => some none
  | .data 1 f => (readProof (f 0)).map some
  | _ => none

def proofCall (access : Access) : ℕ → List V → Option V
  | 1,[.custom (.bytes bs)] => access digests bs
  | 4,[.custom (.bytes bs)] => access rounds bs
  | 6,[.custom (.bytes bs)] => access fields bs
  | 2,[r] | 5,[r] | 7,[r] => branch r
  | 3,[_] => some .absent
  | 8,[.custom (.bytes bs)] => some (.flag bs.isEmpty)
  | _,_ => none

def proofMachine (access : Access) := Code.plain (proofCall access)
def proofVM := proofMachine (@load)

def decode (bs : Octets) :=
  (Code.evaluate proofVM Code.readerProof 20 [blob bs]).bind extract

namespace Proof
abbrev body := Code.readerProof
abbrev PathTo := Path proofVM body
abbrev Done := Total proofVM body

def seed (r : ReplyOf Hashes) : Frame := ⟨2,[(6,packed digests.put r)],()⟩

theorem enter (bs : Octets) :
    (seed ((sequence NativeByteCodec.digest).read bs)).has
      (Code.invoke proofVM body 1 [blob bs] ()) := by
  have call (access : Access) : Code.invoke (proofMachine access) body 1 [blob bs] () =
      Code.resume 6 2 ((access digests bs).map
        (·,Code.before (proofMachine access) body 0 [blob bs] ())) := rfl
  rw [show proofVM = proofMachine (@load) from rfl,call,load_eq digests_agree]
  exact ⟨rfl,rfl,rfl,trivial⟩

def steps (r : Hashes) (s : ReplyOf Rounds) : Frame :=
  ⟨12,[(2,digests.put r),(16,packed rounds.put s)],()⟩

theorem get_rounds (r : Hashes) (bs : Octets) :
    PathTo (seed (some (r,bs))) 4 (steps r ((sequence Rust.roundCodec).read bs)) := by
  intro b
  have call (access : Access) : (proofMachine access).run body ((seed (some (r,bs))).start b) 4 =
      Code.resume 16 12 ((access rounds bs).map
        (·,(seed (some (r,bs))).before (proofMachine access) body b 3)) := rfl
  rw [show proofVM = proofMachine (@load) from rfl,call,load_eq rounds_agree]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

def table (r : Hashes) (s : Rounds) (t : ReplyOf Fields) : Frame :=
  ⟨22,[(2,digests.put r),(12,rounds.put s),(26,packed fields.put t)],()⟩

theorem get_table (r : Hashes) (s : Rounds) (bs : Octets) :
    PathTo (steps r (some (s,bs))) 4 (table r s ((sequence Rust.scalar).read bs)) := by
  intro b
  have call (access : Access) :
      (proofMachine access).run body ((steps r (some (s,bs))).start b) 4 =
        Code.resume 26 22 ((access fields bs).map
          (·,(steps r (some (s,bs))).before (proofMachine access) body b 3)) := rfl
  rw [show proofVM = proofMachine (@load) from rfl,call,load_eq fields_agree]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def output (r : Option Rust.Proof) (v : V) (_ : Unit) := extract v = some r

theorem no_roots : Done (seed none) 5 (output none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem no_rounds (r : Hashes) : Done (steps r none) 7 (output none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem no_table (r : Hashes) (s : Rounds) : Done (table r s none) 9 (output none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

theorem trailing (r : Hashes) (s : Rounds) (t : Fields) (x : Byte) (xs : Octets) :
    Done (table r s (some (t,x::xs))) 11 (output none) := by
  intro b
  exact ⟨_,(),rfl,rfl⟩

theorem returned (r : Hashes) (s : Rounds) (t : Fields) :
    Done (table r s (some (t,[]))) 6 (output (some ⟨r,s,t⟩)) := by
  intro b
  refine ⟨_,(),rfl,?_⟩
  let q : Rust.Proof := ⟨r,s,t⟩
  change (readProof (putProof q)).map some = _
  rw [read_proof]
  rfl

end Proof

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
