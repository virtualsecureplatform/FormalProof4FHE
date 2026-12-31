module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawSeries

@[expose] public section
/-! Link draw to the byte-addressed iterator and the two buffers
of the replay feed. The first buffer wins on success. The second
buffer supplies the packed continuation on exhaustion. -/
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

namespace Sampling
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open HayateTape (Word)
open NativeAtomicIndexLaw (blocks)
open CanonicalByteMask (decode)
variable {m n : ℕ}


abbrev SourceWords := Cursor → ℕ → ℕ → Option (Bytes × Cursor)
abbrev Reader := ℕ → Bytes → Option (List K)

def readAt (f : Feed) (n : ℕ) : Bytes → Option (List K) :=
  Function.extend Registry.shakeInput (fun d =>
    (series (m := responseWords) n (f.first d)).or (series (m := responseWords) n (f.more d))) (fun _ => none)

theorem map_or {X Y : Type} (g : X → Y) (x y : Option X) :
    (x.map g).or (y.map g) = (x.or y).map g := by
  cases x <;> rfl

theorem readAt_eq (f : Feed) (d : Digest) (n : ℕ) :
    readAt f n (Registry.shakeInput d) =
      (f.get (PublicCoin.fields n) d).map List.ofFn := by
  rw [readAt,Registry.shake_inj.extend_apply,series_eq,series_eq,map_or]
  rfl

def logged (n : ℕ) (s : Cursor) := if n = 0 then s else s.ask

def drawVM (start : SourceWords) (read : Reader) : Machine Data Cursor :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 68,[.custom .iter,.word tag,.word n] =>
      (start m.state tag n).map fun (key,t) => (.custom (.key key),{m with state := t})
    | 69,[.custom (.key key),.data 0 _] => some (.custom (.filtered key),m)
    | 70,[range,capture] => do
      let .word 0 := range.field 0 | none
      let .word n := range.field 1 | none
      let .ptr p := capture.field 0 | none
      let .custom (.filtered key) := m.slots p | none
      pure (.custom (.mapped key n),m)
    | 71,[.custom (.mapped key n)] => (read n key).map fun ys =>
      (.custom (.values ys),{m with state := logged n m.state})
    | _,_ => none⟩

def invoke (start : SourceWords) (read : Reader) (s : Cursor) (tag n : ℕ) :
    Option (List K × Cursor) := do
  let (.custom (.values ys),t) ← Code.eval (drawVM start read)
    Code.draw 5 [.custom .iter,.word tag,.word n] s | none
  return (ys,t)

theorem invoke_eq (start : SourceWords) (read : Reader) (s t : Cursor)
    (tag n : ℕ) (key : Bytes) (beg : start s tag n = some (key,t)) :
    invoke start read s tag n = (read n key).map (·,logged n t) := by
  let vm := drawVM start read
  let xs : List Val := [.custom .iter,.word tag,.word n]
  let m := Code.before vm Code.draw 0 xs s
  have step : Code.invoke vm Code.draw 1 xs s =
      Code.resume 5 2 ((start s tag n).map fun (k,u) =>
        (.custom (.key k),{m with state := u})) := by rfl
  rw [beg] at step
  let z := Code.before vm Code.draw 3 xs s
  have last : Code.invoke vm Code.draw 4 xs s =
      Code.resume 0 6 ((read n key).map fun ys =>
        (.custom (.values ys),{z with state := logged n t})) := by
    rw [Code.invoke_add _ _ 1 3,step]
    unfold z Code.before
    rw [Code.invoke_add _ _ 1 2,step]
    rfl
  unfold invoke Code.eval
  rw [Code.invoke_add _ _ 4 1]
  erw [last]
  cases read n key <;> rfl

def draw (H : Hash) (f : Feed) (s : Cursor) (tag n : ℕ) :=
  invoke (Transcript.words H) (readAt f) s tag n

theorem draw_eq (H : Hash) (f : Feed) (s : Cursor) (tag n : ℕ) :
    let t := s.feed H [Wire.request (Fin.ofNat 256 tag) n]
    draw H f s tag n =
      (f.get (PublicCoin.fields n) t.state).map fun vs => (List.ofFn vs,logged n t) := by
  rw [draw,invoke_eq _ _ _ _ _ _ _ (Transcript.words_eq H s tag n),readAt_eq,Option.map_map]
  rfl

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
