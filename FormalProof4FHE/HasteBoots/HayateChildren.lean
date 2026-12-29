module
public import FormalProof4FHE.HasteBoots.HayateIndex
public import FormalProof4FHE.HasteBoots.HayateSeeds
public import FormalProof4FHE.HasteBoots.NativeChildSeedView
import all Init.Data.String.Defs

@[expose] public section
/-!
# Distinguishing the two child streams within and across roles

Inside a role the native application and child-label frames identify
the stream. The index counts effective field and byte challenges. The
two uses of a lookup child or an opening child across roles may have
identical labels. We recover the parent seed from the fixed header
position. The proof charges equality on the actual path without
assuming that the seed function is injective on the whole domain.
-/
namespace FormalProof4FHE.HasteBoots.HayateChildren

open InputIndexedOracle (Input)
open NativeTranscript (utf8)
open TranscriptFrame (Frame Valid encodeMany decodeAll)
open NativeChildSeedView (seededFrames quote quote_complete)
open HayateSeeds (Seed Draw take)
open HayateIndex (Group Layout Located)
open HayateOrder (Transcript)
open HayateAddress (Leaf)
open HayateProfiles (Tape)
open HayatePaths (Follows)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def app := utf8 "HasteBoots framed SHAKE256 child v1"
def lookup := utf8 "classical extension lookup child v1"
def opening := utf8 "classical deferred multi-stage WHIR child v1"

def effective (x : Frame) : Bool :=
  (x.kind == 4 && x.label != utf8 "typed extension identity") ||
  (x.kind == 2 && x.label != HayateSeeds.label && x.label != utf8 "classical child finish")

def group (xs : List Frame) : Group :=
  if xs[1]?.map Frame.message = some app then
    if xs[3]?.map Frame.message = some lookup then .lookup else .opening
  else .parent

def index (input : Input) : Group × ℕ :=
  let xs := (decodeAll input).getD []
  (group xs,(xs.filter effective).length - 1)

theorem identify (profile seed : Seed) (name context : Input) (rest : List Frame)
    (valid : ∀ a ∈ seededFrames profile name context seed ++ rest, Valid a) :
    let z := encodeMany (seededFrames profile name context seed ++ rest)
    index z = (if name = lookup then .lookup else .opening,(rest.filter effective).length-1) ∧
      quote z = some seed := by
  refine ⟨?_,quote_complete _ _ _ _ _ valid⟩
  rw [index,TranscriptFrame.decodeAll_encodeMany _ valid]
  simp only [Option.getD_some,group,seededFrames,List.cons_append,List.nil_append,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,app,↓reduceIte,
    Option.some.injEq,List.filter_cons,effective]
  rfl

theorem lookup_ne_opening : lookup ≠ opening := by decide +kernel

theorem parent (xs : List Frame) (valid : ∀ a ∈ xs, Valid a)
    (root : xs[1]?.map Frame.message ≠ some app) :
    index (encodeMany xs) = (.parent,(xs.filter effective).length-1) := by
  rw [index,TranscriptFrame.decodeAll_encodeMany _ valid]
  simp only [Option.getD_some,group,ite_eq_right root]

variable {D : Type} {W : QReg → Type} {ms ks : List Bool}

/-- The earlier seed is read at a fixed response position in the later
    parent request. The first two responses are the main lookup and PCS
    seeds. -/
def draw (bytes : D → Input) (earlier : ℕ) (domain : D → Prop)
    (pick : (D → Tape) → Leaf W → D) (inside : ∀ f l, domain (pick f l))
    (causal : ∀ f g, (∀ z, ¬ domain z → f z = g z) → pick f = pick g) : Draw D W :=
  ⟨domain,pick,inside,causal,fun z => HayateSeeds.read earlier (bytes z)⟩

def address (bytes : D → Input) (t : Transcript D W ms) (a : Layout ms.length)
    (first last : Seed) (f : D → Tape) (l : Leaf W) :=
  ∀ i, (a.position i).1 ≠ .parent →
    quote (bytes (t.query i f l)) = some (if (a.position i).1 = .lookup then first else last)

structure Link (m : Transcript D W ms) (k : Transcript D W ks) where
  bytes : D → Input
  a : Layout ms.length
  b : Layout ks.length
  main : Located m a (index ∘ bytes)
  key : Located k b (index ∘ bytes)
  after : a.offset+a.early+a.late ≤ b.offset
  follows : Follows m k
  gkr : Draw D W
  pcs : Draw D W

namespace Link

variable {m : Transcript D W ms} {k : Transcript D W ks} (p : Link m k)

/-- Check the headers only on the path under consideration. -/
def matched (f : D → Tape) (l : Leaf W) :=
  address p.bytes m p.a (p.gkr.earlier (p.gkr.pick f l)) (p.pcs.earlier (p.pcs.pick f l)) f l ∧
  address p.bytes k p.b (take (f (p.gkr.pick f l))) (take (f (p.pcs.pick f l))) f l

def repeated (f : D → Tape) (l : Leaf W) := p.gkr.repeated f l ∨ p.pcs.repeated f l

theorem separate (f : D → Tape) (l : Leaf W) (ok : p.matched f l) (fresh : ¬ p.repeated f l) :
    HayatePaths.disjoint m k f l := by
  intro i j eq
  obtain ⟨label,child⟩ := p.main.overlap p.key p.after f l i j eq
  have old := ok.1 j (label ▸ child)
  have new := ok.2 i child
  rw [eq,old,label] at new
  by_cases h : (p.b.position i).1 = .lookup
  · rw [ite_eq_left h,ite_eq_left h] at new
    exact fresh (Or.inl (Option.some.inj new).symm)
  rw [ite_eq_right h,ite_eq_right h] at new
  exact fresh (Or.inr (Option.some.inj new).symm)

theorem ready (f : D → Tape) (l : Leaf W) (ok : p.matched f l) :
    p.repeated f l ∨ HayateOverlap.ready k.schedule f l := by
  by_cases h : p.repeated f l
  · exact Or.inl h
  exact Or.inr (HayatePaths.supported m k p.follows f l (p.main.once p.key f l) (p.separate f l ok h))

end Link

end
end FormalProof4FHE.HasteBoots.HayateChildren
