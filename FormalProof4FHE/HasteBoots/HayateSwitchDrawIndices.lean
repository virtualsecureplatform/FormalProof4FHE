module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawMask

@[expose] public section
/-! Execution of indices. Retain the original masked words as proof
data and update the live vector separately through the two mutable
calls for sorting and deduplication. -/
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


abbrev IndexReader := Bytes → ℕ → IX → Option (List ℕ)

def indexReader (f : Feed) (key : Bytes) (count : ℕ) (st : IX) :=
  Function.extend Registry.shakeInput (fun d => masked st count (f.first d)) (fun _ => none) key

def editIndices (p : ℕ) (m : Locals IndexData Cursor) (op : List ℕ → List ℕ) :
    Reply IndexData Cursor :=
  match m.slots p with
  | .custom (.list old xs) => some (.absent,m.write p (.custom (.list old (op xs))))
  | _ => none

def indexVM (start : SourceWords) (read : IndexReader) : Machine IndexData Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 68,[.custom .tape,.word tag,.word n] =>
      (start m.state tag n).map fun (k,t) => (.custom (.key k),{m with state := t})
    | 91,[.custom (.key k),.word n] => some (.custom (.limited k n),m)
    | 92,[.custom (.limited k n),cap] =>
      (read k n (cap.field 0)).map fun ys =>
        (.custom (.list ys ys),{m with state := logged n m.state})
    | 93,[v] => some (v,m)
    | 94,[.ptr p] => some (.ptr p,m)
    | 95,[.ptr p] => editIndices p m (fun vs => vs.mergeSort)
    | 96,[.ptr p] => editIndices p m List.dedup
    | _,_ => none⟩

def indexRun (start : SourceWords) (read : IndexReader)
    (s : Cursor) (domain count : ℕ) : Option (List ℕ × List ℕ × Cursor) := do
  let (.custom (.list seen out),t) ← Code.eval (indexVM start read) Code.indices 8
    [.custom .tape,layer domain count] s | none
  return (seen,out,t)

theorem indexRun_eq (start : SourceWords) (read : IndexReader) (s t : Cursor)
    (domain count : ℕ) (key : Bytes) (beg : start s 4 count = some (key,t)) :
    indexRun start read s domain count =
      (read key count (layer domain count)).map fun ys =>
        (ys,ys.mergeSort.dedup,logged count t) := by
  let vm := indexVM start read
  let xs : List IX := [.custom .tape,layer domain count]
  let m := Code.before vm Code.indices 0 xs s
  have step : Code.invoke vm Code.indices 1 xs s =
      Code.resume 6 2 ((start s 4 count).map fun (k,u) =>
        (.custom (.key k),{m with state := u})) := by rfl
  rw [beg] at step
  let z := Code.before vm Code.indices 2 xs s
  have got : Code.invoke vm Code.indices 3 xs s =
      Code.resume 4 5 ((read key count (layer domain count)).map fun ys =>
        (.custom (.list ys ys),{z with state := logged count t})) := by
    rw [Code.invoke_add _ _ 1 2,step]
    unfold z Code.before
    rw [Code.invoke_add _ _ 1 1,step]
    rfl
  unfold indexRun Code.eval
  rw [Code.invoke_add _ _ 3 5]
  erw [got]
  cases read key count (layer domain count) <;> rfl

def indices (H : Hash) (f : Feed) (s : Cursor) (domain count : ℕ) :=
  indexRun (Transcript.words H) (indexReader f) s domain count

theorem indices_eq (H : Hash) (f : Feed) (s : Cursor)
    {b domain : ℕ} (eq : domain = 2^b) (le : b ≤ 64)
    (cnt : n ≤ responseWords) (pos : 0 < n) :
    let t := s.feed H [Wire.request 4 n]
    let ids := NativeIndexRequest.typedDraws b n (HayateQuantumFold.firstBytes cnt (f.first t.state))
    indices H f s domain n = some ((List.ofFn ids).map Fin.val,Wire.positions ids,t.ask) := by
  rw [indices,indexRun_eq _ _ _ _ _ _ _ (Transcript.words_eq H s 4 n)]
  unfold indexReader
  rw [Registry.shake_inj.extend_apply,masked_eq eq le cnt,Option.map_some,logged,
    ite_eq_right pos.ne']
  rfl

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
