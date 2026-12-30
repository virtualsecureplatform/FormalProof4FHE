module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderFieldResult

@[expose] public section
/-! There is no length prefix around the two coefficients of a
polynomial. The second read starts at the exact suffix of the first. -/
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

open NativePrefixCodec (product)
abbrev Pair := Sextic × Sextic

def putPair (x : Pair) : V := vec scalar [x.1,x.2]

def readPair (v : V) : Option Pair := do
  let .vector 2 f := v | none
  let x ← readScalar (f 0)
  let y ← readScalar (f 1)
  return (x,y)

theorem read_pair (x : Pair) : readPair (putPair x) = some x := rfl

def runOn (child : Run X) (put : Put X) (bs : Octets) :=
  (child bs).map (packed put)

def pairCall : ℕ → List V → Option V
  | 26,[.custom (.bytes bs)] => runOn field scalar bs
  | 27,[r] => branch r
  | 91,[_] => some .absent
  | _,_ => none

def pairVM : VM := Code.plain pairCall

def pair : Run Pair := execute pairVM Code.readerPair 8 readPair

namespace Pair
abbrev body := Code.readerPair

def seed (r : ReplyOf Sextic) : Frame := ⟨2,[(6,packed scalar r)],()⟩

theorem enter (bs : Octets) :
    (seed (Rust.scalar.read bs)).has (Code.invoke pairVM body 1 [blob bs] ()) := by
  let m := Code.before pairVM body 0 [blob bs] ()
  change Entry.has _ (Code.resume 6 2 ((runOn field scalar bs).map (·,m)))
  rw [runOn,field_eq]
  exact ⟨rfl,rfl,rfl,trivial⟩

def second (x : Sextic) (r : ReplyOf Sextic) : Frame :=
  ⟨9,[(2,scalar x),(16,packed scalar r)],()⟩

theorem right (x : Sextic) (t : Octets) :
    Path pairVM body (seed (some (x,t))) 3 (second x (Rust.scalar.read t)) := by
  intro b
  let m := (seed (some (x,t))).before pairVM body b 2
  change Entry.has _ (Code.resume 16 9 ((runOn field scalar t).map (·,m)))
  rw [runOn,field_eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem result (x : Sextic) (r : ReplyOf Sextic) :
    Total pairVM body (second x r) 4
      (post readPair (r.map fun s => ((x,s.1),s.2))) := by
  intro b
  rcases r with _ | ⟨y,t⟩ <;> refine ⟨_,(),rfl,?_⟩ <;> rfl

theorem missing : Total pairVM body (seed none) 7 (post readPair none) :=
  Total.returned (v := .absent) (s := ()) (fun _ => rfl) rfl

end Pair

theorem pair_eq (bs : Octets) :
    pair bs = some ((product Rust.scalar Rust.scalar).read bs) := by
  apply total (n := 1) (k := 7) (Pair.enter bs)
  dsimp only [product]
  cases h : Rust.scalar.read bs with
  | none => exact Pair.missing
  | some x => exact (Pair.result x.1 _).after (Pair.right x.1 x.2) (by decide)

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
