module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitPacked

@[expose] public section
/-! Scalar and eight-way Merkle callbacks with a caller-owned output.
The scalar index and the scaled SIMD index both fit the u32 cast.
The destination may initially contain arbitrary values. -/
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

def args (p : Body) (l i : ℕ) (src : V) : List V :=
  [single (.word l),single (.pair (.word i) (.pair src (Code.borrow p)))]

abbrev Callback := ℕ → ℕ → V → V → Option V
abbrev Scalar := ℕ → ℕ → V → V → Option V

def run (vm : VM) (p : Body) (l i : ℕ) (src dst : V) :=
  (Code.mutate vm p 3 (args p l i src) dst ()).map fun r => r.2.1

def narrowVM (f : Scalar) : VM := Code.plain fun id xs =>
  match id,xs with
  | 827,[.word l,.word i,a,b] => f l i a b
  | _,_ => none

def narrow (H : Hash) : Callback := run (narrowVM (scalar H)) Code.treeNarrow

def half (a b : V) := array 2 fun j => if j = 0 then a else b

theorem single_write {f : Scalar} {l i : ℕ} {a b : Digest} {z : V}
    (ok : f l (i % 2^32) (digest a) (digest b) = some z) (old : V) :
    run (narrowVM f) Code.treeNarrow l i (half (digest a) (digest b)) old = some z := by
  let p := Code.treeNarrow
  let xs := Code.external p (args p l i (half (digest a) (digest b))) old
  let m := Code.before (narrowVM f) p 2 xs ()
  have step : Code.invoke (narrowVM f) p 3 xs () = Code.resume 7 6
      ((f l (i % 2^32) (digest a) (digest b)).map (·,m)) := rfl
  rw [ok] at step
  unfold run Code.mutate
  rw [step]
  rfl

theorem narrow_eq (H : Hash) (l i : ℕ) (hi : i < 2^32) (a b : Digest) (old : V) :
    narrow H l i (half (digest a) (digest b)) old = some (digest (H (node l i (a,b)))) := by
  apply single_write
  rw [Nat.mod_eq_of_lt hi,scalar_eq]

def copyTo (v : V) (k : ℕ) (m : Locals Data Unit) : Option (V × Locals Data Unit) := do
  let .vector n _ := m.slots k | none
  let .vector d _ := v | none
  if n = d then some (.empty,m.write k v) else none

def wideVM (g : Convert) (f : Tagged) : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 823,[env] => (g (env.field 0)).map (·,m)
    | 824,[.word l,.word i,vs] => (f l i vs).map (·,m)
    | 503,[.ptr k,v] => copyTo v k m
    | _,_ => none⟩

def wide (t : Tagged) : Callback := run (wideVM group (packed t)) Code.treeWide

namespace Eight

abbrev p := Code.treeWide
abbrev slot := p.locals.length

def mid (l i : ℕ) (pairs old : V) : Frame :=
  ⟨2,[(1,single (.word l)),(4,.word i),(6,Code.borrow p),(7,pairs),(slot,old)],()⟩

def out (v old : V) : Frame :=
  ⟨4,[(6,Code.borrow p),(10,v),(slot,old)],()⟩

variable (g : Convert) (f : Tagged) {l i : ℕ} {a b : V}

theorem load (l i : ℕ) (src : Store) (old : V) (ok : g (.vector 16 src) = some a) :
    (mid l i a old).has (Code.invoke (wideVM g f) p 1
      (Code.external p (args p l i (.vector 16 src)) old) ()) := by
  let m := Code.before (wideVM g f) p 0 (Code.external p (args p l i (.vector 16 src)) old) ()
  change (mid l i a old).has (Code.resume 7 2 ((g (.vector 16 src)).map (·,m)))
  rw [ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem applyBatch (old : V) (hi : i*8+8 ≤ 2^32) (ok : f l (i*8) a = some b) :
    Path (wideVM g f) p (mid l i a old) 1 (out b old) := by
  intro bank
  let m := (mid l i a old).before (wideVM g f) p bank 0
  change (out b old).has (Code.resume 10 4 ((f l (i*8 % 2^64 % 2^32) a).map (·,m)))
  rw [Nat.mod_eq_of_lt (show i*8 < 2^64 by omega),Nat.mod_eq_of_lt (by omega),ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write (src dst : Store) :
    Path (wideVM g f) p (out (.vector 8 src) (.vector 8 dst)) 1
      ⟨6,[(slot,.vector 8 src)],()⟩ := by
  intro bank
  exact ⟨rfl,rfl,rfl,trivial⟩

end Eight

theorem wide_eq {t : Tagged} {H : Hash} (ok : Correct t H) {l i : ℕ}
    (hl : l < 256) (hi : i*8+8 ≤ 2^32) (xs : Children) (old : Store) :
    wide t l i (array 16 (digest ∘ xs)) (.vector 8 old) =
      some (array 8 (digest ∘ outputs H l (i*8) xs)) := by
  have a := Eight.load group (packed t) l i _ (.vector 8 old) (group_eq xs)
  have b := Eight.applyBatch group (packed t) (.vector 8 old) hi (packed_eq ok hl hi xs)
  have c := b.trans (Eight.write group (packed t) _ old)
  obtain ⟨m,h⟩ := Entry.restart a
  obtain ⟨s,h'⟩ := Entry.restart (c m)
  unfold Eight.p at h h'
  unfold wide run Code.mutate array
  rw [show 3 = 1+(1+1) from rfl,Code.invoke_add,h,h']
  rfl

end Node

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
