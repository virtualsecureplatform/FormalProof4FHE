module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitReturn

@[expose] public section
/-! Link the Rust tree builder to the length, depth, size and
initialization helpers. The old allocation may have arbitrary contents. -/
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

namespace Grow
open Walk (Writer Correct)

abbrev p := Code.treeBuild
abbrev slot := p.locals.length
abbrev Lookup := V → ℕ → Option V

def calls (w : Writer) (find : Lookup) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 305,[.vector n _] => some (.word n,m)
  | 508,[.word n] => (depth n).map (·,m)
  | 509,[.word d] => (size d).map (·,m)
  | 510,[leaves,z,.word n] => (init leaves z n).map (·,m)
  | 121,[.ptr k] => some (.ptr k,m)
  | 511,[.ptr k,.word d,_] =>
    (Walk.run w d (m.slots k)).map (fun v => (.empty,m.write k v))
  | 126,[v] => some (v,m)
  | 512,[v,.word s] => (find v s).map (·,m)
  | _,_ => none

def program (w : Writer) (find : Lookup) : VM := ⟨globals,calls w find⟩
def vm (w : Writer) := program w lastSlot
def args (v z : V) : List V := [Code.borrow p,v,z,Walk.label]
def build (w : Writer) (old v z : V) : Option (V × V) :=
  (Code.mutate (vm w) p 9 (args v z) old ()).map fun x => (.pair (x.1.field 0) (x.1.field 1),x.2.1)

def measured (d : ℕ) (f : Store) (z : V) : Frame :=
  ⟨5,[(1,Code.borrow p),(2,.vector (2^d) f),(3,z),(4,Walk.label),(5,.word d)],()⟩

def sized (d : ℕ) (f : Store) (z : V) : Frame :=
  ⟨7,[(1,Code.borrow p),(2,.vector (2^d) f),(3,z),(4,Walk.label),(5,.word d),(8,.word (slots d))],()⟩

def allocated (d : ℕ) (f : Store) : Frame :=
  ⟨8,[(1,Code.borrow p),(4,Walk.label),(5,.word d),(8,.word (slots d)),
    (10,.vector (slots d) f)],()⟩

def filling (d : ℕ) (f : Store) : Frame :=
  ⟨11,[(1,Code.borrow p),(4,Walk.label),(5,.word d),(8,.word (slots d)),(16,Code.borrow p),
    (slot,.vector (slots d) f)],()⟩

variable (w : Writer) (d : ℕ) (f : Store) (z : V)

theorem measure (old : V) (hi : d < 32) :
    (measured d f z).has (Code.invoke (vm w) p 2
      (Code.external p (args (.vector (2^d) f) z) old) ()) := by
  let xs := Code.external p (args (.vector (2^d) f) z) old
  let m := Code.before (vm w) p 1 xs ()
  change (measured d f z).has (Code.resume 5 5 ((depth (2^d)).map (·,m)))
  rw [depth_eq d (by omega)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem dimensions (hi : d < 32) :
    Path (vm w) p (measured d f z) 1 (sized d f z) := by
  intro b
  let m := (measured d f z).before (vm w) p b 0
  change (sized d f z).has (Code.resume 8 7 ((size d).map (·,m)))
  rw [size_eq d (by omega)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem prepare :
    Path (vm w) p (sized d f z) 1 (allocated d (initial (2^d) f z)) := by
  intro b
  let m := (sized d f z).before (vm w) p b 0
  change (allocated d (initial (2^d) f z)).has (Code.resume 10 8
    ((init (.vector (2^d) f) z (slots d)).map (·,m)))
  rw [init_eq _ _ _ _ (Layout.room d)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem replace :
    Path (vm w) p (allocated d f) 2 (filling d f) := by
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Grow

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
