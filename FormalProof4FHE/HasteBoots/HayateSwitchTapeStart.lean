module
public import FormalProof4FHE.HasteBoots.HayateSwitchTapeFields

@[expose] public section
/-! The prepared weight discriminant selects the direct field
encoding or the digest. Run both branches, then use the extracted
start body to establish the complete frame order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Transcript
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)


def basic (commit : Update Bytes) (encode : Update (List K)) : Calls Data Cursor :=
  fun id xs m =>
    match id,xs with
    | 21,[.ptr p,.word tag,.custom (.elements ys)] => changeTape p m (encode · tag ys)
    | 29,[.custom (.digest d)] => (digestRef d).map (·,m)
    | 30,[.ptr p,.word tag,.custom (.bytes ys)] => changeTape p m (commit · tag ys)
    | _,_ => none

def prepared (xs : List K) (d : Option Digest) : Val :=
  .pair (.custom (.elements xs)) (match d with
    | none => .absent
    | some v => .present (.custom (.digest v)))

def absorb (H : Hash) (s : Cursor) (prep : Val) : Option Cursor := do
  let steps := match prep.field 1 with
    | .data 1 _ => 3
    | _ => 2
  let (_,v,t) ← Code.mutate ⟨Code.sexticGlobal,basic (bind H) (fields H)⟩ Code.absorb steps
    [prep,Code.borrow Code.absorb] (receiver s.state) s
  extract v t

def preparedFrame (xs : List K) (d : Option Digest) : Frame :=
  match d with
  | none => fieldFrame 1 xs
  | some v => ⟨13,List.ofFn v⟩

theorem absorb_eq (H : Hash) (s : Cursor) (xs : List K) (d : Option Digest) :
    absorb H s (prepared xs d) = some (s.feed H [preparedFrame xs d]) := by
  unfold absorb
  rw [bind_spec,fields_spec]
  cases d <;> rfl

def startVM (commit : Update Bytes) (encode : Update (List K))
    (take : Cursor → Val → Option Cursor) : Machine Data Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 56,[prep,.ptr p] => changeTape p m (take · prep)
    | _,_ => basic commit encode id xs m⟩

def start (H : Hash) (s : Cursor) (tag root : Digest)
    (xs : List K) (d : Option Digest) (ys : List K) : Option Cursor := do
  let (v,t) ← Code.eval (startVM (bind H) (fields H) (absorb H)) Code.start 5
    [.pair .empty (.custom (.digest tag)),.custom (.digest root),prepared xs d,
      .custom (.elements ys)] s
  extract v t

theorem start_eq (H : Hash) (s : Cursor) (tag root : Digest)
    (xs : List K) (d : Option Digest) (ys : List K) :
    start H s tag root xs d ys = some ({s with state := tag}.feed H
      [⟨0,List.ofFn root⟩,preparedFrame xs d,fieldFrame 2 ys]) := by
  unfold start
  rw [bind_spec,fields_spec]
  let vm := startVM (committed H) (absorbed H) (absorb H)
  let vs : List Val := [.pair .empty (.custom (.digest tag)),.custom (.digest root),
    prepared xs d,.custom (.elements ys)]
  let m := Code.before vm Code.start 2 vs s
  let afterRoot := {s with state := tag}.feed H [⟨0,List.ofFn root⟩]
  have step : Code.invoke vm Code.start 3 vs s =
      Code.resume 12 6 ((absorb H afterRoot (prepared xs d)).bind fun t =>
        some (.absent,{ m.write 5 (receiver t.state) with state := t })) := by rfl
  rw [absorb_eq] at step
  unfold Code.eval
  rw [Code.invoke_add _ _ 3 2]
  erw [step]
  rfl

end Transcript

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
