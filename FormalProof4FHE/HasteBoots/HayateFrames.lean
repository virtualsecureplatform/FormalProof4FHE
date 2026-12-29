module
public import FormalProof4FHE.HasteBoots.HayateOrder

@[expose] public section
/-!
# Structured prefixes and the part that requires hash binding

A packet records just the successive submitted messages up to the
current round. Equality of packets yields equality of all earlier
packets, without putting future messages or past responses into
the query. Messages can depend on previous responses and on a
separate commitment oracle. A parser for the reached messages
suffices to recover the test. A compressed digest needs its own
binding argument to be used as this representation.
-/
namespace FormalProof4FHE.HasteBoots.HayateFrames

open HayateProfiles (Tape)
open HayateAddress (Leaf Program)
open HayateOrder (Transcript)
open HayateSecurity (Event)
open HayateChecks (Test)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

abbrev Packet (M : Type) (k : ℕ) := Σ i : Fin k, Fin (i.val+1) → M

variable {D M A : Type} {W : QReg → Type} {bs : List Bool}

structure Frames (D M : Type) (W : QReg → Type) (bs : List Bool) where
  encode : Packet M bs.length → D
  unique : Function.Injective encode
  message : Fin bs.length → (D → Tape) → Leaf W → List Tape → M

namespace Frames
variable (p : Frames D M W bs)

def side (f : D → Tape) (z : D) := if z ∈ Set.range p.encode then 0 else f z

def tag (z : D) : Option (Fin bs.length) :=
  if h : z ∈ Set.range p.encode then some h.choose.1 else none

theorem tagged (x : Packet M bs.length) : p.tag (p.encode x) = some x.1 := by
  have h : p.encode x ∈ Set.range p.encode := ⟨x,rfl⟩
  rw [tag,dite_eq_left h,p.unique h.choose_spec]

theorem separate (i : Fin bs.length) (f g : D → Tape)
    (same : ∀ z, p.tag z ≠ some i → f z = g z) : p.side f = p.side g := by
  funext z
  by_cases hz : z ∈ Set.range p.encode
  · simp [side,hz]
  simp [side,hz,same z (by simp [tag,hz])]

def messages (i : Fin bs.length) (f : D → Tape) (l : Leaf W) (xs : List Tape) :
    Fin (i.val+1) → M :=
  fun j => p.message ⟨j.val,by omega⟩ (p.side f) l (xs.take j.val)

def transcript : Transcript D W bs where
  tag := p.tag
  request := fun i f l xs => p.encode ⟨i,p.messages i f l xs⟩
  tagged := fun _ _ _ _ => p.tagged _

theorem prior : p.transcript.prior := by
  intro i j _ f g same
  funext l xs
  simp only [transcript]
  unfold messages
  rw [p.separate j f g same]

theorem causal : p.transcript.schedule.causal := p.transcript.causal p.prior

theorem inject {i : Fin bs.length} {f g : D → Tape} {l a : Leaf W} {xs ys : List Tape}
    (equal : p.transcript.request i f l xs = p.transcript.request i g a ys) :
    p.messages i f l xs = p.messages i g a ys := by
  have h := p.unique (show p.encode ⟨i,p.messages i f l xs⟩ =
    p.encode ⟨i,p.messages i g a ys⟩ from equal)
  exact eq_of_heq (Sigma.mk.inj h).2

theorem earlier : p.transcript.extendsPrefix := by
  intro i j lt f g l a xs ys eq
  have h := p.inject eq
  change p.encode ⟨j,p.messages j f l _⟩ = p.encode ⟨j,p.messages j g a _⟩
  apply congrArg p.encode
  apply congrArg (Sigma.mk j)
  funext k
  have bound : k.val ≤ j.val := by omega
  simpa only [messages,List.take_take,min_eq_left bound] using
    congrFun h ⟨k.val,by omega⟩

/-- A parser only needs to work along the reached history. Its inputs
    contain neither the future messages nor the current response. -/
def ReadsReached (v : Program D A W bs) (allowed : Event D W)
    (parser : (D → Tape) → Packet M bs.length → List Tape → Option Test) :=
  ∀ f l, allowed f l → ∀ i : Fin bs.length,
    let xs := p.transcript.history f l i.val
    parser (p.side f) ⟨i,p.messages i f l xs⟩ xs = some ((v f l).current xs)

theorem reached {v : Program D A W bs} {allowed : Event D W}
    {parser : (D → Tape) → Packet M bs.length → List Tape → Option Test}
    (parse : p.ReadsReached v allowed parser) (f : D → Tape) (l : Leaf W) (ok : allowed f l) :
    p.transcript.schedule.resolved v allowed f l := by
  intro i g a good same eq
  have old := p.transcript.previous f l p.earlier i g a same eq
  have msgs := p.inject (i := i) (f := f) (g := g) (l := l) (a := a)
    (xs := p.transcript.history f l i.val) (ys := p.transcript.history g a i.val) eq
  have h := parse f l ok i
  dsimp only at h
  rw [p.separate i f g same,msgs,old,parse g a good i] at h
  rw [HayateAddress.Schedule.test,HayateAddress.Schedule.test,p.transcript.raw,p.transcript.raw,
    p.transcript.take f l _ _ i.isLt.le le_rfl,p.transcript.take g a _ _ i.isLt.le le_rfl,
    old,(Option.some.inj h).symm]

/-- The reader is a deterministic interpretation of the messages
    already seen and the commitment oracle. It may be partial on
    malformed packets. -/
def Reads (v : Program D A W bs) (allowed : Event D W)
    (parser : (D → Tape) → Packet M bs.length → List Tape → Option Test) :=
  ∀ f l, allowed f l → ∀ i : Fin bs.length, ∀ xs : List Tape, xs.length = i.val →
    parser (p.side f) ⟨i,p.messages i f l xs⟩ xs = some ((v f l).current xs)

theorem resolves {v : Program D A W bs} {allowed : Event D W}
    {parser : (D → Tape) → Packet M bs.length → List Tape → Option Test}
    (parse : p.Reads v allowed parser) (f : D → Tape) (l : Leaf W) (ok : allowed f l) :
    p.transcript.schedule.resolved v allowed f l := by
  apply p.transcript.resolved f l _ _ p.earlier _ ok
  intro i f g l a xs hf hg same len eq
  have h := parse f l hf i xs len
  rw [p.separate i f g same,p.inject eq,parse g a hg i xs len] at h
  exact congrArg Test.bad (Option.some.inj h).symm

end Frames
end
end FormalProof4FHE.HasteBoots.HayateFrames
