module
public import FormalProof4FHE.HasteBoots.HayateFrames
public import FormalProof4FHE.HasteBoots.TranscriptFrame

@[expose] public section
/-!
# The length-framed input of a SHAKE transcript

A chunk ends at a selected request. The selection can ignore
deterministic declarations and administrative requests. Framing
of labels and messages uses the two u64 little-endian lengths
from the native implementation. No payload injectivity is used.
The result applies to one transcript stream. A child receives a
digest of its parent, requiring an additional binding argument.
-/
namespace FormalProof4FHE.HasteBoots.HayateWire

open TranscriptFrame (Frame Valid encodeMany)
open InputIndexedOracle (Input Byte)
open HayateFrames (Packet Frames)
open HayateProfiles (Tape)
open HayateAddress (Leaf)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def requested (x : Frame) := x.kind = 2 ∨ x.kind = 4

structure Chunk (mark : Frame → Prop) (cap : ℕ) where
  body : List Frame
  last : Frame
  earlier : ∀ x ∈ body, ¬ mark x
  terminal : mark last
  fits : ∀ x ∈ body ++ [last], Valid x
  size : (encodeMany (body ++ [last])).length ≤ cap

variable {mark : Frame → Prop} {cap k : ℕ}

theorem split {x y : Frame} {xs ys a b : List Frame}
    (left : ∀ z ∈ xs, ¬ mark z) (l : mark x)
    (right : ∀ z ∈ ys, ¬ mark z) (r : mark y)
    (eq : xs ++ (x::a) = ys ++ (y::b)) : xs = ys ∧ x = y ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,List.cons.inj eq⟩
    | cons z zs =>
      have hz := (List.cons.inj eq).1
      exact False.elim (right z (by simp) (hz ▸ l))
  | cons z zs ih =>
    cases ys with
    | nil =>
      have hz := (List.cons.inj eq).1
      exact False.elim (left z (by simp) (hz.symm ▸ r))
    | cons w ws =>
      obtain ⟨h,e⟩ := List.cons.inj eq
      obtain ⟨t,p,q⟩ := ih (fun x hx => left x (by simp [hx]))
        (fun x hx => right x (by simp [hx])) e
      exact ⟨by rw [h,t],p,q⟩

def blocks (a : List (Chunk mark cap)) := a.flatMap fun x => x.body ++ [x.last]

theorem valid (a : List (Chunk mark cap)) : ∀ x ∈ blocks a, Valid x := by
  intro x hx
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hx
  exact c.fits x hc

theorem blocks_injective : Function.Injective (blocks (mark := mark) (cap := cap)) := by
  intro a b eq
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c cs =>
      simp [blocks] at eq
  | cons c cs ih =>
    cases b with
    | nil => simp [blocks] at eq
    | cons d ds =>
      change (c.body ++ [c.last]) ++ blocks cs = (d.body ++ [d.last]) ++ blocks ds at eq
      simp only [List.append_assoc,List.singleton_append] at eq
      obtain ⟨body,last,rest⟩ := split c.earlier c.terminal d.earlier d.terminal eq
      have h : c = d := by
        cases c
        cases d
        simp only at body last
        subst_vars
        rfl
      rw [h,ih rest]

theorem append (f g : List Frame) : encodeMany (f++g) = encodeMany f ++ encodeMany g := by
  induction f with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

theorem bound (a : List (Chunk mark cap)) : (encodeMany (blocks a)).length ≤ a.length * cap := by
  induction a with
  | nil => simp [blocks,encodeMany]
  | cons c cs ih =>
    change (encodeMany ((c.body ++ [c.last]) ++ blocks cs)).length ≤ _
    rw [append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (cs.length*cap)]
    exact Nat.add_le_add c.size ih

def bytes (a : Packet (Chunk mark cap) k) := encodeMany (blocks (List.ofFn a.2))

theorem bytes_injective : Function.Injective (bytes (mark := mark) (cap := cap) (k := k)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e := blocks_injective (TranscriptFrame.encodeMany_injective _ _
    (valid (List.ofFn x)) (valid (List.ofFn y)) h)
  have k : i = j := by
    have len := congrArg List.length e
    simp only [List.length_ofFn] at len
    exact Fin.ext (Nat.succ.inj len)
  subst j
  rw [List.ofFn_injective e]

/-- The finite byte domain is the exact input, with its length retained. -/
abbrev Bounded (n : ℕ) := Σ l : Fin (n+1), Fin l.val → Byte

def address (a : Packet (Chunk mark cap) k) : Bounded (k*cap) :=
  ⟨⟨(bytes a).length,Nat.lt_succ_of_le ((bound (List.ofFn a.2)).trans
    (Nat.mul_le_mul_right cap (by rw [List.length_ofFn]; exact a.1.isLt)))⟩,(bytes a).get⟩

def contents {n : ℕ} (b : Bounded n) : Input := List.ofFn b.2

theorem actual (a : Packet (Chunk mark cap) k) : contents (address a) = bytes a :=
  List.ofFn_get _

theorem address_injective :
    Function.Injective (address (mark := mark) (cap := cap) (k := k)) := by
  intro x y eq
  apply bytes_injective
  rw [← actual,← actual,eq]

def frames {bs : List Bool} {W : QReg → Type}
    (send : Fin bs.length → (Bounded (bs.length*cap) → Tape) → Leaf W →
      List Tape → Chunk mark cap) :
    Frames (Bounded (bs.length*cap)) (Chunk mark cap) W bs := ⟨address,address_injective,send⟩

end
end FormalProof4FHE.HasteBoots.HayateWire
