module
public import FormalProof4FHE.HasteBoots.HayateSwitchFollows

@[expose] public section
/-! A transcript cursor for one deterministic execution. The verifier returns
the digest inputs and the ordered XOF addresses it actually used. A short
packet and a rejected proof are separate outcomes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay



structure Cursor where
  state : Digest
  queries : List Bytes
  draws : List Digest

inductive Outcome where
  | done (s : Cursor)
  | dry (s : Cursor)
  | reject

def Cursor.record (s : Cursor) (xs : List Bytes) : Cursor :=
  {s with queries := s.queries ++ xs}

def Cursor.feed (H : Hash) (s : Cursor) : List Frame → Cursor
  | [] => s
  | x::xs =>
    let key := chain s.state x.tag x.data
    Cursor.feed H ⟨H key,s.queries ++ [key],s.draws⟩ xs

def Cursor.ask (s : Cursor) : Cursor := {s with draws := s.draws ++ [s.state]}

/-- A response prefix and an arbitrary continuation packed into a second
buffer. Only the first prefix is used in the probability calculation. -/
structure Feed where
  first : Coins
  more : Coins

def Feed.get (f : Feed) {X : Type} (read : Response → Option X) (d : Digest) :=
  (read (f.first d)).or (read (f.more d))

theorem Feed.early (f : Feed) {X : Type} {read : Response → Option X} {d : Digest}
    {x : X} (h : read (f.first d) = some x) : f.get read d = some x := by
  rw [Feed.get,h]; rfl

def sample {X : Type} (H : Hash) (f : Feed) (s : Cursor) (xs : List Frame)
    (read : Response → Option X) (k : X → Cursor → Outcome) : Outcome :=
  let t := Cursor.feed H s xs
  match f.get read t.state with
  | none => .dry t.ask
  | some x => k x t.ask

/-- Every recorded hash agrees with the measured database. The first 25
draws are available in the visible output. -/
def Backed (b : Registry) (H : Hash) (names : Names) (s : Cursor) :=
  (∀ x ∈ s.queries, b.has x ∧ b.hash x = H x) ∧
    ∀ i d, s.draws[i]? = some d → Label names i d

def Report (b : Registry) (H : Hash) (names : Names) : Outcome → Prop
  | .done s | .dry s => Backed b H names s
  | .reject => False

def Certified (b : Registry) (H : Hash) (f : Feed) (names : Names) (style : Metadata)
    (s : Cursor) {p : Script Response} (c : Codec Metadata p) :=
  Backed b H names s ∧ Follows b f.first names style s.state s.draws.length c

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {xs ys : List Frame} {p : Script Response}
    {X : Type} [Fintype X] [Nonempty X] {k : X → Script Response}

theorem Backed.record {keys : List Bytes} (h : Backed b H names (s.record keys)) :
    Backed b H names s ∧ ∀ x ∈ keys, b.has x ∧ b.hash x = H x :=
  ⟨⟨fun x hx => h.1 x (List.mem_append_left _ hx),h.2⟩,
    fun x hx => h.1 x (List.mem_append_right _ hx)⟩

theorem Backed.ask (h : Backed b H names s.ask) :
    Backed b H names s ∧ Label names s.draws.length s.state := by
  refine ⟨⟨h.1,?_⟩,h.2 _ _ (by simp [Cursor.ask])⟩
  intro i d hi
  have lt := List.getElem?_eq_some_iff.mp hi
  apply h.2
  rw [Cursor.ask,List.getElem?_append_left lt.choose]
  exact hi

theorem Cursor.count (s : Cursor) (H : Hash) (xs : List Frame) :
    (Cursor.feed H s xs).draws = s.draws := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [Cursor.feed,ih]

theorem Backed.feed (h : Backed b H names (Cursor.feed H s xs)) :
    Backed b H names s ∧ Segment b s.state xs (Cursor.feed H s xs).state := by
  induction xs generalizing s with
  | nil => exact ⟨h,trivial,rfl⟩
  | cons x xs ih =>
    rw [Cursor.feed] at h ⊢
    obtain ⟨start,vis,e⟩ := ih h
    have step := start.1 _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨⟨fun y hy => start.1 y (List.mem_append_left _ hy),start.2⟩,?_,?_⟩
    · rw [Visited,step.2]
      exact ⟨step.1,vis⟩
    · change post b.hash (b.hash (chain s.state x.tag x.data)) xs = _
      rw [step.2]
      exact e

namespace Certified

theorem send {enc : Encoding Metadata X} {c : ∀ x, Codec Metadata (k x)}
    (x : X) (ok : enc.ok style x)
    (tail : Certified b H f names style (Cursor.feed H s (enc.put style x)) (c x)) :
    Certified b H f names style s (Codec.send enc c) := by
  obtain ⟨start,seg⟩ := tail.1.feed
  exact ⟨start,Follows.send x ok seg (by rw [← Cursor.count s H (enc.put style x)]; exact tail.2)⟩

theorem before {c : Codec Metadata p} {quiet : calls xs = 0}
    (tail : Certified b H f names style (Cursor.feed H s xs) c) :
    Certified b H f names style s (Codec.before xs quiet c) := by
  obtain ⟨start,seg⟩ := tail.1.feed
  exact ⟨start,Follows.before seg (by rw [← Cursor.count s H xs]; exact tail.2)⟩

theorem draw {r : Request Response X (2^268) (2^266)} {c : ∀ x, Codec Metadata (k x)}
    {one : calls xs = 1} {run : X → Cursor → Outcome}
    (pass : Report b H names (sample H f s xs r.read run))
    (tail : ∀ x, f.get r.read (Cursor.feed H s xs).state = some x →
      Report b H names (run x (Cursor.feed H s xs).ask) →
      Certified b H f names style (Cursor.feed H s xs).ask (c x)) :
    Certified b H f names style s (Codec.draw (r := r) xs one c) := by
  let t := Cursor.feed H s xs
  have count : t.draws = s.draws := s.count H xs
  have ok : Backed b H names t.ask ∧
      ∀ x, f.get r.read t.state = some x →
        Follows b f.first names style t.state (s.draws.length+1) (c x) := by
    simp only [sample] at pass
    cases eq : f.get r.read t.state with
    | none =>
      rw [eq] at pass
      exact ⟨pass,fun _ h => nomatch h⟩
    | some x =>
      rw [eq] at pass
      obtain ⟨seen,win⟩ := tail x eq pass
      refine ⟨seen,?_⟩
      intro y h
      cases Option.some.inj h
      change Follows b f.first names style t.state t.ask.draws.length (c x) at win
      simpa only [Cursor.ask,List.length_append,List.length_singleton,count] using win
  obtain ⟨prev,label⟩ := ok.1.ask
  obtain ⟨start,seg⟩ := Backed.feed (s := s) (xs := xs) prev
  rw [count] at label
  exact ⟨start,Follows.draw seg label (fun x eq => ok.2 x (f.early eq))⟩

end Certified

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
