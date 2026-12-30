module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitBuild

@[expose] public section
/-! The public MerkleTree entry installs the input size, vector, depth
and root. Normalize only the four fields declared in the release layout. -/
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

namespace Tree
open Walk (Writer Correct)

def record (d r g n : V) := fields [d,r,g,n]
def read (v : V) := record (v.field 0) (v.field 1) (v.field 2) (v.field 3)
def empty : V := .vector 0 (fun _ => .empty)

def newCalls : Action
  | 119,[] => pad
  | 303,[] => some empty
  | _,_ => none

def new := (Code.evaluate (Code.plain newCalls) Code.treeNew 3 []).map read
def fresh := record (.word 0) zeros empty (.word 0)

theorem new_eq : new = some fresh := by
  change some (record (.word 0) (pad.getD .empty) empty (.word 0)) = _
  rw [pad_eq]
  rfl

abbrev Builder := V → V → V → Option (V × V)
abbrev p := Code.treeGenerate

def calls (build : Builder) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 305,[.vector n _] => some (.word n,m)
  | 119,[] => pad.map (·,m)
  | 306,[.subptr k [2],leaves,z,_] =>
    (build ((m.slots k).field 2) leaves z).map (fun x =>
      (x.1,m.write k ((m.slots k).replace [2] x.2)))
  | _,_ => none

def vm (build : Builder) : VM := ⟨globals,calls build⟩

def args (v : V) : List V := [Code.borrow p,v]
def fill (build : Builder) (state v : V) :=
  (Code.mutate (vm build) p 3 (args v) state ()).map (fun x => read x.2.1)

theorem fill_eq (build : Builder) (d : ℕ) (f g : Store) (r : Digest)
    (h : build empty (.vector (2^d) f) zeros =
      some (.pair (.word d) (digest r),.vector (slots d) g)) :
    fill build fresh (.vector (2^d) f) =
      some (record (.word d) (digest r) (.vector (slots d) g) (.word (2^d))) := by
  let xs := Code.external p (args (.vector (2^d) f)) fresh
  let m := Code.before (vm build) p 2 xs ()
  let k := p.locals.length
  have last : Code.invoke (vm build) p 3 xs () = Code.resume 7 6
      ((build empty (.vector (2^d) f) (pad.getD .empty)).map (fun x =>
        (x.1,m.write k ((m.slots k).replace [2] x.2)))) := rfl
  rw [pad_eq,Option.getD_some,h] at last
  change (Code.observe (vm build) p (Code.invoke (vm build) p 3 xs ())).map
    (fun x => read x.2.1) = _
  rw [last]
  rfl

def generate (w : Writer) (state v : V) := fill (Grow.build w) state v
def complete (w : Writer) (v : V) := do
  let state ← new
  generate w state v

theorem complete_eq {w : Writer} {d n : ℕ} {H : Hash} {c : ℕ → Column n} {f : Store}
    (spec : Correct w H) (hi : d < 32)
    (leaves : ∀ i, i < 2^d → f i = digest (H (leaf i (c i)))) :
    ∃ g, complete w (.vector (2^d) f) =
        some (record (.word d) (digest (root H c d)) (.vector (slots d) g) (.word (2^d))) ∧
      Layout.Holds H c d 0 g := by
  obtain ⟨g,h,ok⟩ := Grow.build_eq spec empty zeros hi leaves
  refine ⟨g,?_,ok⟩
  rw [complete,new_eq]
  exact fill_eq _ _ _ _ _ h

end Tree

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
