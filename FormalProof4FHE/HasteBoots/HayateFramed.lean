module
public import FormalProof4FHE.HasteBoots.HayateDispatch

@[expose] public section
/-!
# Header and tuple-pair checks on serialized inputs

The parser uses the complete encoded input, including its length.
The count of earlier operations inside a parent or child is local
to that stream. No assumption on the collision resistance of a
field receipt is needed for the immediately preceding tuple draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateFramed

open InputIndexedOracle (Input)
open TranscriptFrame (Frame Valid encodeMany decodeAll decodeAll_sound decodeAll_encodeMany)
open NativeChildSeedView (seededFrames quote quote_complete)
open HayateSeeds (Seed take response responses)
open HayateChildren (effective address)
open HayateDispatch (Plan)
open HayateProfiles (Tape)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateIndex (Layout)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

theorem uniqueBytes {n : ℕ} : Function.Injective (@HayateWire.contents n) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  change List.ofFn x = List.ofFn y at eq
  have e : i = j := by
    apply Fin.ext
    simpa using congrArg List.length eq
  subst j
  rw [List.ofFn_injective eq]

def adjacent (x y : Input) :=
  ∃ (xs ys : List Frame) (a b : Frame), effective a = true ∧
    (∀ w ∈ ys, effective w ≠ true) ∧
    decodeAll x = some (xs++[a]) ∧ decodeAll y = some (((xs++[a])++ys)++[b])

theorem previous {x x' y : Input} (left : adjacent x y) (right : adjacent x' y) : x = x' := by
  obtain ⟨p,q,a,b,ha,hq,hx,hy⟩ := left
  obtain ⟨r,s,c,d,hc,hs,hx',hy'⟩ := right
  have rev := congrArg List.reverse (Option.some.inj (hy.symm.trans hy'))
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at rev
  have same := HayateWire.split (mark := fun x => effective x = true)
    (xs := q.reverse) (ys := s.reverse) (fun z hz => hq z (List.mem_reverse.mp hz)) ha
    (fun z hz => hs z (List.mem_reverse.mp hz)) hc (List.cons.inj rev).2
  have eq : p = r := List.reverse_injective same.2.2
  rw [(decodeAll_sound _ _ hx).2,(decodeAll_sound _ _ hx').2,eq,same.2.1]

variable {D : Type} {W : QReg → Type} {ms ks bs : List Bool}

theorem preserves (bytes : D → Input) (unique : Function.Injective bytes)
    (t : Transcript D W bs) (i j : Fin bs.length)
    (pair : ∀ f l, adjacent (bytes (t.query j f l)) (bytes (t.query i f l)))
    (f : D → Tape) (l : Leaf W) : HayateInterrupt.preserves t i j f l := by
  intro g a _ eq
  apply unique
  exact previous (pair f l) (by rw [eq]; exact pair g a)

/-- A response frame at a specified position on the parent. -/
def records (z : Input) (n : ℕ) (value : Seed) :=
  ∃ xs ys, (responses xs).length = n ∧ decodeAll z = some (xs ++ response value :: ys)

theorem restores {z : Input} {n : ℕ} {value : Seed} (h : records z n value) :
    HayateSeeds.read n z = value := by
  obtain ⟨xs,ys,rfl,ok⟩ := h
  have valid := decodeAll_sound _ _ ok
  rw [valid.2]
  exact HayateSeeds.recorded value valid.1

def child (z : Input) (value : Seed) :=
  ∃ profile name context rest, decodeAll z = some (seededFrames profile name context value ++ rest)

theorem header {z : Input} {value : Seed} (h : child z value) : quote z = some value := by
  obtain ⟨profile,name,context,rest,ok⟩ := h
  have valid := decodeAll_sound _ _ ok
  rw [valid.2]
  exact quote_complete _ _ _ _ _ valid.1

def children (bytes : D → Input) (t : Transcript D W bs) (a : Layout bs.length)
    (first last : Seed) (f : D → Tape) (l : Leaf W) :=
  ∀ i, (a.position i).1 ≠ .parent →
    child (bytes (t.query i f l)) (if (a.position i).1 = .lookup then first else last)

theorem quotes {bytes : D → Input} {t : Transcript D W bs} {a : Layout bs.length}
    {first last : Seed} {f : D → Tape} {l : Leaf W}
    (h : children bytes t a first last f l) : address bytes t a first last f l :=
  fun i hi => header (h i hi)

/-- Four actual header checks suffice for the comparison of seeds.
    The earlier two values may be taken from the main child traces. -/
theorem matched (p : Plan D W ms ks) (f : D → Tape) (l : Leaf W) (gkr pcs : Seed)
    (first : records (p.encode (p.link.gkr.pick f l)) 0 gkr)
    (second : records (p.encode (p.link.pcs.pick f l)) 1 pcs)
    (main : children p.encode p.first p.a gkr pcs f l)
    (key : children p.encode p.second p.b (take (f (p.link.gkr.pick f l)))
      (take (f (p.link.pcs.pick f l))) f l) :
    p.link.matched f l := by
  refine ⟨?_,quotes key⟩
  change address p.encode p.first p.a
    (HayateSeeds.read 0 (p.encode (p.link.gkr.pick f l)))
    (HayateSeeds.read 1 (p.encode (p.link.pcs.pick f l))) f l
  rw [restores first,restores second]
  exact quotes main

end
end FormalProof4FHE.HasteBoots.HayateFramed
