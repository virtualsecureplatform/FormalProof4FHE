module
public import FormalProof4FHE.HasteBoots.HayateSwitchLedger

@[expose] public section
/-! Reconstruct a winning play from one path through a decoded verifier.
Unvisited branches carry arbitrary plays. Each visited request contributes
its actual digest to the visible output. -/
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

variable {b : Registry} {f : Coins} {names : Names} {style : Metadata} {d e : Digest} {i : ℕ}
    {p : Script Response} {X : Type} [Fintype X] [Nonempty X] {k : X → Script Response}
    {xs ys : List Frame}


def post (H : Hash) (d : Digest) (xs : List Frame) :=
  xs.foldl (fun h x => H (chain h x.tag x.data)) d

theorem post_append (H : Hash) (d : Digest) (xs ys : List Frame) :
    post H d (xs ++ ys) = post H (post H d xs) ys := List.foldl_append

def Visited (b : Registry) : Digest → List Frame → Prop
  | _, [] => True
  | d, x::xs => b.has (chain d x.tag x.data) ∧
      Visited b (b.hash (chain d x.tag x.data)) xs

theorem Visited.append (h : Visited b d xs) (g : Visited b (post b.hash d xs) ys) :
    Visited b d (xs ++ ys) := by
  induction xs generalizing d with
  | nil => exact g
  | cons x xs ih => exact ⟨h.1,ih h.2 g⟩

theorem Visited.recorded {role : Bool} (start : b.Recorded role xs)
    (h : Visited b (b.run role xs) ys) : b.Recorded role (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simpa
  | cons y ys ih =>
    have t := ih (start.next y h.1) (by rw [Registry.run_next]; exact h.2)
    simpa using t

def Segment (b : Registry) (d : Digest) (xs : List Frame) (e : Digest) :=
  Visited b d xs ∧ post b.hash d xs = e

def Label (names : Names) (i : ℕ) (d : Digest) := ∀ h : i < 25, d = names ⟨i,h⟩

def Follows (b : Registry) (f : Coins) (names : Names) (style : Metadata)
    (d : Digest) (i : ℕ) {p : Script Response} (c : Codec Metadata p) :=
  let coin := fun t => f (post b.hash d (c.frames style t))
  ∃ a : p.Play, p.win a coin ∧
    ∀ j t, p.locate a coin j = some t → c.valid style t ∧
      Visited b d (c.frames style t) ∧ Label names (i+j) (post b.hash d (c.frames style t))

namespace Follows

theorem finish {result : Prop} (h : result) :
    Follows b f names style d i (Codec.finish result) :=
  ⟨(),h,fun _ t => nomatch t⟩

theorem send {enc : Encoding Metadata X} {c : ∀ x, Codec Metadata (k x)}
    (x : X) (ok : enc.ok style x) (log : Segment b d (enc.put style x) e)
    (tail : Follows b f names style e i (c x)) :
    Follows b f names style d i (Codec.send enc c) := by
  obtain ⟨vis,rfl⟩ := log
  obtain ⟨a,win,next⟩ := tail
  let strat : (Dialogue.send k).Play := ⟨x,a⟩
  refine ⟨strat,?_,?_⟩
  · rw [Dialogue.win]
    simpa only [Codec.send,post_append] using win
  · intro j t h
    rw [Dialogue.locate] at h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Codec.send,post_append] at hu
    obtain ⟨valid,rest,name⟩ := next j u hu
    exact ⟨⟨ok,valid⟩,vis.append rest,by simpa only [Codec.send,post_append] using name⟩

theorem before {c : Codec Metadata p} {quiet : calls xs = 0}
    (log : Segment b d xs e) (tail : Follows b f names style e i c) :
    Follows b f names style d i (Codec.before xs quiet c) := by
  obtain ⟨vis,rfl⟩ := log
  obtain ⟨a,win,next⟩ := tail
  refine ⟨a,by simpa only [Codec.before,post_append] using win,?_⟩
  intro j t h
  simp only [Codec.before,post_append] at h
  obtain ⟨ok,rest,name⟩ := next j t h
  exact ⟨ok,vis.append rest,by simpa only [Codec.before,post_append] using name⟩

theorem draw {r : Request Response X (2^268) (2^266)}
    {c : ∀ x, Codec Metadata (k x)} {one : calls xs = 1}
    (log : Segment b d xs e) (label : Label names i e)
    (tail : ∀ x, r.read (f e) = some x → Follows b f names style e (i+1) (c x)) :
    Follows b f names style d i (Codec.draw (r := r) xs one c) := by
  obtain ⟨vis,rfl⟩ := log
  unfold Follows at tail
  dsimp only at tail
  choose! a win next using tail
  let strat : (Dialogue.draw r k).Play := a
  refine ⟨strat,?_,?_⟩
  · rw [Dialogue.win]
    simp only [Codec.draw,Option.elim_none,Option.elim_some,List.append_nil,post_append]
    cases eq : r.read (f (post b.hash d xs)) with
    | none => trivial
    | some x => exact win x eq
  · intro j t h
    cases j with
    | zero =>
      rw [Dialogue.locate] at h
      have eq : (none : Option (Σ x, (k x).Addr)) = t := Option.some.inj h
      subst t
      simp only [Codec.draw,Option.elim_none,List.append_nil,Nat.add_zero]
      exact ⟨trivial,vis,label⟩
    | succ j =>
      rw [Dialogue.locate] at h
      simp only [Codec.draw,Option.elim_none,Option.elim_some,List.append_nil,post_append] at h
      obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨ok,rest,name⟩ := next x hx j u hu
      rw [show i+1+j = i+j.succ by omega] at name
      exact ⟨ok,vis.append rest,by simpa only [Codec.draw,Option.elim_some,post_append] using name⟩

theorem transport {x y : Script Response} (eq : x = y) {c : Codec Metadata y}
    (h : Follows b f names style d i c) :
    Follows (p := x) b f names style d i ((congrArg (Codec Metadata) eq).mpr c) := by
  subst y
  exact h

theorem failure {c : Codec Metadata p} {fail : Prop} (h : fail)
    (tail : Follows b f names style d i c) :
    Follows b f names style d i (onFailure fail c) := by
  unfold onFailure
  split
  · exact transport (ite_eq_left h) tail
  · contradiction

theorem charge {a : Setup} {role : Bool}
    (seeded : b.has (setupInput role (b.rest role)))
    (h : Follows b f names style (b.seed role) 0 (branchCode b liveRoots a role)) :
    charged a b f names := by
  obtain ⟨play,win,next⟩ := h
  let w : Proof a := (style,⟨role,play⟩)
  have info : ∀ j t, atIndex b f w j = some t →
      (labels b a).valid w t ∧ Label names j ((labels b a).name w t) := by
    intro j t loc
    unfold atIndex Program PublicCoin.joint at loc
    rw [Dialogue.locate] at loc
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp loc
    obtain ⟨ok,rest,name⟩ := next j u hu
    rw [Nat.zero_add] at name
    have recorded := Visited.recorded (xs := []) (role := role) (b := b) (.start seeded) rest
    exact ⟨⟨ok,recorded⟩,name⟩
  exact ⟨w,win,fun i _ t loc => (info i t loc).1,fun i t loc => (info i t loc).2 i.isLt⟩

end Follows

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
