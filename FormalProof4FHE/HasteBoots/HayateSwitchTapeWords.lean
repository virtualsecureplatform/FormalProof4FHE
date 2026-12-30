module
public import FormalProof4FHE.HasteBoots.HayateSwitchTapeStart
public import FormalProof4FHE.HasteBoots.HayateSwitchDigest

@[expose] public section
/-! Request absorption precedes XOF initialization. The iterator is
named by its exact SHAKE input. Merely constructing it leaves the
draw log unchanged, as needed for the empty head request. -/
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


def wordVM (commit : Update Bytes) : Machine Data Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 89,[.word n] => some (.custom (.bytes (littleEndian 8 n)),m)
    | 29,[.custom (.digest d)] => (digestRef d).map (·,m)
    | 30,[.ptr p,.word tag,.custom (.bytes ys)] => changeTape p m (commit · tag ys)
    | 187,[] => some (.custom (.xof []),m)
    | 188,[.ptr p,v] => do
      let .custom (.xof buf) := m.slots p | none
      let b ← asBytes v
      pure (.absent,m.write p (.custom (.xof (buf ++ b))))
    | 189,[.custom (.xof key)] => some (.custom (.reader key),m)
    | 190,[capture] => some (capture.field 0,m)
    | _,_ => none⟩

def words (H : Hash) (s : Cursor) (tag n : ℕ) : Option (Bytes × Cursor) := do
  let (.custom (.reader key),v,t) ← Code.mutate (wordVM (bind H)) Code.words 8
    [Code.borrow Code.words,.word tag,.word n] (receiver s.state) s | none
  return (key,← extract v t)

theorem words_eq (H : Hash) (s : Cursor) (tag n : ℕ) :
    let t := s.feed H [Wire.request (Fin.ofNat 256 tag) n]
    words H s tag n = some (Registry.shakeInput t.state,t) := by
  unfold words
  rw [bind_spec]
  rfl


def query {Y : Type} (H : Hash) (f : Feed) (s : Cursor) (tag n : ℕ)
    (read : Response → Option Y) : Option (Y × Cursor) := do
  let (key,t) ← words H s tag n
  let v ← Function.extend Registry.shakeInput (f.get read) (fun _ => none) key
  return (v,t.ask)

theorem query_eq {Y : Type} (H : Hash) (f : Feed) (s : Cursor) (tag n : ℕ)
    (read : Response → Option Y) :
    let t := s.feed H [Wire.request (Fin.ofNat 256 tag) n]
    query H f s tag n read = (f.get read t.state).map fun v => (v,t.ask) := by
  simp only [query,words_eq,Option.bind_eq_bind,Option.bind_some,Registry.shake_inj.extend_apply,
    Option.pure_def]
  cases f.get read (s.feed H [Wire.request (Fin.ofNat 256 tag) n]).state <;> rfl

end Transcript

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
