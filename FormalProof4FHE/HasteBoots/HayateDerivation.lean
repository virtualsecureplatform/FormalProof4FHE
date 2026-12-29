module
public import FormalProof4FHE.HasteBoots.HayateOperations
public import FormalProof4FHE.HasteBoots.HayateByteCalls

@[expose] public section
/-!
# A parser from prefix agreement

A family of proposed reports can use arbitrary completed
transcripts. To be implementable by a single parser it suffices
that two runs agreeing on the public history and earlier tapes
give the same report on each cache. The construction chooses a
representative of each realizable prefix once, before the game.
A prefix with no representative gives an empty label.
-/
namespace FormalProof4FHE.HasteBoots.HayateDerivation

open InputIndexedOracle (Input)
open HayateHistory (Page read)
open HayateChronology (Segment prior)
open HayateByteDomain (D left)
open HayateByteCalls (Parser)
open HayateProfiles (Tape)
open HayatePresentation (View)
open HayateScript (Script)
open HayateRequests (Reader)
open HayateInstructions (Label Match)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

variable {P A S G : Type} {bs : List Bool} {play : P → Script A bs} {v : View play} {n : ℕ}

abbrev Render (v : View play) := Fin bs.length → Page → List Tape → Label v.Data

def parser (name : S → Fin bs.length → D n) (render : Render v) : Parser n S v where
  name := name
  decode i g x := ((read x).map (fun p => render i p (prior p g i.val))).widen (by decide)

structure Family (n : ℕ) (S G : Type) (v : View play) where
  name : S → Fin bs.length → D n
  state : G → S
  log : G → Cache
  tape : G → D n → Tape
  label : G → Fin bs.length → Label v.Data

namespace Family

variable (a : Family n S G v)

def keys (z : G) := a.name (a.state z)

def past (z : G) (i : Fin bs.length) := (List.ofFn (a.tape z ∘ a.keys z)).take i.val

def atPage (z : G) (i : Fin bs.length) (p : Page) :=
  (read (left n (a.keys z i))).read (a.log z) = some p

def agrees := ∀ i p (x y : G), a.atPage x i p → a.atPage y i p →
  a.past x i = a.past y i → ∀ d : Cache, (a.label x i).read d = (a.label y i).read d

def tracked := ∀ z, Segment (a.log z) (left n) (a.keys z)

def print : Render v := fun i p l =>
  if h : ∃ z, a.atPage z i p ∧ a.past z i = l then a.label h.choose i
  else HayateFollow.constant _ none

theorem represents (ok : a.agrees) {i : Fin bs.length} {z : G} {p : Page}
    (h : a.atPage z i p) :
    (a.print i p (a.past z i)).read = (a.label z i).read := by
  have any : ∃ y, a.atPage y i p ∧ a.past y i = a.past z i := ⟨z,h,rfl⟩
  rw [print,dite_eq_left any]
  exact funext (ok i p any.choose z any.choose_spec.1 h any.choose_spec.2)

def source := parser a.name a.print
def reader := a.source.source.reader

theorem raw (z : G) (i : Fin bs.length) :
    (a.reader.raw (a.tape z) (a.state z)).take i.val = a.past z i := rfl

theorem match_at (ok : a.agrees) (seen : a.tracked) (z : G) (i : Fin bs.length) :
    let x := a.reader.name (a.state z) i
    Match (a.log z) (a.reader.parse i (Reader.blank (a.tape z) x) x) (a.label z i) := by
  obtain ⟨p,h,hp⟩ := (seen z).tapes (left n) _ (a.tape z) i
  have label := a.represents ok (i := i) (z := z) (p := p) h
  let x := a.keys z i
  let g := HayateByteReader.oracle (left n) (Reader.blank (a.tape z) x)
  let d := a.source.decode i g (left n x)
  have resolved : d.read (a.log z) = some (a.print i p (a.past z i)) := by
    change ((read (left n x)).read (a.log z)).map
      (fun q => a.print i q (prior q g i.val)) = _
    change (read (left n x)).read (a.log z) = some p at h
    change prior p g i.val = a.past z i at hp
    rw [h,Option.map_some,hp]
  exact HayateInstructions.decoded (d := d) resolved label

theorem from_track {z : G} {j : ℕ} {b : HayateOperations.Branch} {l : List Input}
    {s : NativeTranscript.Transcript} {pre rest : List Input}
    (t : HayateOperations.Track (a.log z) j b l s)
    (eq : b.all l = pre ++ List.ofFn (left n ∘ a.keys z) ++ rest) :
    Segment (a.log z) (left n) (a.keys z) :=
  ⟨pre,rest,eq ▸ t.seen⟩

end Family
end
end FormalProof4FHE.HasteBoots.HayateDerivation
