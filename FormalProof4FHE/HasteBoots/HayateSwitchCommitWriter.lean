module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitChunks

@[expose] public section
/-! The release layer writer executes both Rayon pipelines. The
parallel library supplies indexed zip and disjoint writes. Each
iteration runs the selected extracted callback with its environment,
including the chunk sizes and mutable borrow from the caller. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Node
open WhirMultiProof (node)
open TranscriptFrame (littleEndian)

def scatter (f : Scatter) (l k n : ℕ) (src : Store) (m : Locals Data Unit) :
    Option (V × Locals Data Unit) := do
  let .vector d dst := m.slots k | none
  (f l n src d dst).map fun a => (.empty,m.write k a)

def each (f : Scatter) (width count : ℕ) (it env : V) (m : Locals Data Unit) :
    Option (V × Locals Data Unit) := do
  let .data 1 z := it | none
  let .word l := env.field 0 | none
  let left := (z 0).field 0
  let right := (z 0).field 1
  let .word w := left.field 0 | none
  let .word c := right.field 0 | none
  let .vector n src := left.field 1 | none
  let .ptr k := right.field 1 | none
  if w = width ∧ c = count then scatter f l k n src m else none

def program (a b : Scatter) : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 747,[v,w] | 122,[v,w] => some (.pair w v,m)
    | 748,[v] => some (.pair (.word 1) v,m)
    | 749,[u,v] | 750,[u,v] => some (.pair u v,m)
    | 751,[v] | 752,[v] => some (.present v,m)
    | 753,[it,env] => each b 16 8 it env m
    | 754,[it,env] => each a 2 1 it env m
    | _,_ => none⟩

abbrev writerBody := Code.treeWrite

def inputs (l : ℕ) (flag : Bool) (src : V) :=
  [Walk.label,.word l,.flag flag,src,Code.borrow writerBody]

def execute (a b : Scatter) : Walk.Writer := fun l flag src dst =>
  (Code.mutate (program a b) writerBody 6 (inputs l flag src) dst ()).map fun p => p.2.1

theorem execute_eq (a b : Scatter) (l : ℕ) (flag : Bool) (n : ℕ) (src : Store)
    (d : ℕ) (dst : Store) {v : V}
    (h : (if flag then b else a) l n src d dst = some v) :
    execute a b l flag (.vector n src) (.vector d dst) = some v := by
  let p := writerBody
  let xs := Code.external p (inputs l flag (.vector n src)) (.vector d dst)
  let m := Code.before (program a b) p 5 xs ()
  have run : Code.invoke (program a b) p 6 xs () =
      Code.resume (if flag then 7 else 16) (if flag then 20 else 22)
        (((if flag then b else a) l n src d dst).map
          fun r => (.empty,m.write p.locals.length r)) := by
    cases flag <;> rfl
  rw [h] at run
  unfold execute Code.mutate
  rw [run]
  cases flag <;> rfl

def writer (H : Hash) (t : Tagged) : Walk.Writer :=
  execute (byOne (narrow H)) (byEight (wide t))

theorem writer_correct {t : Tagged} {H : Hash} (ok : Correct t H) :
    Walk.Correct (writer H t) H := by
  intro l k hl hk xs old
  have hn : 2^k ≤ 2^32 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  apply execute_eq
  split
  · have h8 : 8 ≤ 2^k := of_decide_eq_true ‹_›
    have h3 : 3 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at h8
    exact eight_eq ok l _ xs old hl hn (show 2^3 ∣ 2^k from Nat.pow_dvd_pow 2 h3)
  · exact one_eq H l _ xs old hn

end Node

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
