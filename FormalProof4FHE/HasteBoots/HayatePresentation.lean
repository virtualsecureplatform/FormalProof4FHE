module
public import FormalProof4FHE.HasteBoots.HayateGuide

@[expose] public section
/-!
# Binding a verifier request via the data of a subprotocol

A presentation allows multiple native representations of the same
stage. A representation is needed only for the phase currently in
progress. No canonical choice of a prover completion or of a native
opening at an unreached stage is required. Only tapes within the
current phase accompany the projected data. Equal presentations
can be compared even when earlier phases have different responses.
-/
namespace FormalProof4FHE.HasteBoots.HayatePresentation

open HayateGuide (Guide mapped earlier later)
open HayateProfiles (Tape)
open HayateScript (Script)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

variable {A B P Q : Type} {bs cs : List Bool}

structure View (play : P → Script A bs) where
  Data : Type
  shows : P → List Tape → Data → Prop
  fixed : ∀ p q xs ys l, xs.length < bs.length → ys.length < bs.length →
    shows p xs l → shows q ys l → ((play p).current xs).bad = ((play q).current ys).bad

namespace View
variable {play : P → Script A bs}

def direct (u : Guide play) : View play where
  Data := List Tape × u.Data
  shows p xs l := (xs,u.view p xs) = l
  fixed := by
    rintro p q xs ys _ h _ rfl eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact u.determined p q _ h e.symm

/-- Equality is checked on the input to a phase. It does not require
    injectivity of the representation. -/
def represented (f : Q → P) (u : Guide (fun q => play (f q))) : View play where
  Data := List Tape × u.Data
  shows p xs l := ∃ q, f q = p ∧ (xs,u.view q xs) = l
  fixed := by
    rintro _ _ xs ys _ h _ ⟨p,rfl,rfl⟩ ⟨q,rfl,eq⟩
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact u.determined p q _ h e.symm

variable (u : View play)

def pull (f : Q → P) : View (fun q => play (f q)) where
  Data := u.Data
  shows q := u.shows (f q)
  fixed _ _ := u.fixed _ _

def map (f : P → A → B) : View (fun p => (play p).map (f p)) where
  Data := u.Data
  shows := u.shows
  fixed := by
    intro p q xs ys l h k v w
    rw [mapped,mapped]
    exact u.fixed p q xs ys l h k v w

def bind (next : P → A → Script B cs)
    (v : View (fun z : P × A => next z.1 z.2)) :
    View (fun p => (play p).bind (next p)) where
  Data := u.Data ⊕ v.Data
  shows p xs l := match l with
    | .inl a => xs.length < bs.length ∧ u.shows p xs a
    | .inr b => bs.length ≤ xs.length ∧
      v.shows (p,(play p).run xs) (xs.drop bs.length) b
  fixed := by
    intro p q xs ys l h k
    rw [List.length_append] at h k
    cases l with
    | inl a =>
      rintro ⟨early,hp⟩ ⟨first,hq⟩
      rw [earlier _ _ _ early,earlier _ _ _ first]
      exact u.fixed p q xs ys a early first hp hq
    | inr b =>
      rintro ⟨late,hp⟩ ⟨second,hq⟩
      rw [later _ _ _ late,later _ _ _ second]
      exact v.fixed _ _ (xs.drop bs.length) (ys.drop bs.length) b
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) hp hq

end View
end
end FormalProof4FHE.HasteBoots.HayatePresentation
