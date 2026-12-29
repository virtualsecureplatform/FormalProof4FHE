module
public import FormalProof4FHE.HasteBoots.HayateCollect

@[expose] public section
/-!
# The data visible before each verifier draw

A guide projects a completed proof onto data for the next request.
Equality of the projections at the same prior tapes determines the
test. The sequential composition below asks for data from only one
side of a bind. Result maps cost no extra data, even when those maps
use later prover messages.
-/
namespace FormalProof4FHE.HasteBoots.HayateGuide

open HayateScript (Script)
open HayateProfiles (Tape)
open HayateChecks (Test)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {A B P Q D : Type} {bs cs : List Bool}

theorem mapped (a : Script A bs) (f : A → B) (past : List Tape) :
    (a.map f).current past = a.current past := by
  induction a generalizing past with
  | done => rfl
  | ask _ _ _ ih =>
    cases past with
    | nil => rfl
    | cons x xs => exact ih x xs

theorem earlier (a : Script A bs) (f : A → Script B cs) (past : List Tape)
    (h : past.length < bs.length) : (a.bind f).current past = a.current past := by
  induction a generalizing past with
  | done => simp at h
  | ask _ _ _ ih =>
    cases past with
    | nil => rfl
    | cons x xs => exact ih x xs (Nat.lt_of_succ_lt_succ h)

theorem later (a : Script A bs) (f : A → Script B cs) (past : List Tape)
    (h : bs.length ≤ past.length) :
    (a.bind f).current past = (f (a.run past)).current (past.drop bs.length) := by
  induction a generalizing past with
  | done => rfl
  | ask _ _ _ ih =>
    cases past with
    | nil => simp at h
    | cons x xs => exact ih x xs (Nat.le_of_succ_le_succ h)

structure Guide (play : P → Script A bs) where
  Data : Type
  view : P → List Tape → Data
  determined : ∀ a b xs, xs.length < bs.length → view a xs = view b xs →
    ((play a).current xs).bad = ((play b).current xs).bad

namespace Guide
variable {play : P → Script A bs} (u : Guide play)

/-- Use for a block entirely determined at entry. -/
def whole (play : P → Script A bs) : Guide play where
  Data := P
  view x _ := x
  determined _ _ _ _ same := by rw [same]

def done (value : P → A) : Guide (fun p => Script.done (value p)) where
  Data := Unit
  view _ _ := ()
  determined _ _ _ _ _ := rfl

def pull (f : Q → P) : Guide (fun x => play (f x)) where
  Data := u.Data
  view x := u.view (f x)
  determined _ _ _ := u.determined _ _ _

def map (f : P → A → B) : Guide (fun p => (play p).map (f p)) where
  Data := u.Data
  view := u.view
  determined := by
    intro p q xs h eq
    rw [mapped,mapped]
    exact u.determined p q xs h eq

def bind (next : P → A → Script B cs)
    (v : Guide (fun z : P × A => next z.1 z.2)) :
    Guide (fun p => (play p).bind (next p)) where
  Data := u.Data ⊕ v.Data
  view p xs := if xs.length < bs.length then .inl (u.view p xs)
    else .inr (v.view (p,(play p).run xs) (xs.drop bs.length))
  determined := by
    intro p q xs h eq
    rw [List.length_append] at h
    by_cases before : xs.length < bs.length
    · rw [earlier _ _ _ before,earlier _ _ _ before]
      exact u.determined p q xs before (Sum.inl.inj (by simpa only [ite_eq_left before] using eq))
    rw [later _ _ _ (le_of_not_gt before),later _ _ _ (le_of_not_gt before)]
    apply v.determined (p,_) (q,_) _ (by rw [List.length_drop]; omega)
    simpa only [ite_eq_right before,Sum.inr.injEq] using eq

def ask {b : Bool} (t : D → Test)
    (limit : ∀ x, b = false → HayateCosts.light (t x).bad)
    (visible : P → D) (next : P → Tape → Script A bs)
    (v : Guide (fun z : P × Tape => next z.1 z.2)) :
    Guide (fun p => Script.ask (t (visible p)) (limit _) (next p)) where
  Data := D ⊕ v.Data
  view p xs := match xs with
    | [] => .inl (visible p)
    | x :: ys => .inr (v.view (p,x) ys)
  determined := by
    intro p q xs h eq
    cases xs with
    | nil =>
      have := Sum.inl.inj eq
      simp only [Script.current,this]
    | cons x ys => exact v.determined (p,x) (q,x) ys (Nat.lt_of_succ_lt_succ h) (Sum.inr.inj eq)

/-- Statically chosen parameters such as a domain size may change
    the type of the next message. Their values are included. -/
def family {X : Type} {B : X → Type} (f : ∀ x, B x → Script A bs)
    (g : ∀ x, Guide (f x)) : Guide (fun z : Σ x, B x => f z.1 z.2) where
  Data := Σ x, (g x).Data
  view z xs := ⟨z.1,(g z.1).view z.2 xs⟩
  determined := by
    rintro ⟨x,a⟩ ⟨y,b⟩ xs h eq
    obtain ⟨rfl,e⟩ := Sigma.mk.inj eq
    exact (g x).determined a b xs h (eq_of_heq e)

def sequence : (n : ℕ) → (f : P → Fin n → Script A bs) →
    (∀ i, Guide (fun p => f p i)) →
    Guide (fun p => HayateCollect.sequence n (f p))
  | 0, _, _ => done _
  | n+1, f, g =>
    (g 0).bind _ (((sequence n (fun p i => f p i.succ) (fun i => g i.succ)).pull
      (fun z : P × A => z.1)).map (B := Fin (n+1) → A) (fun z rest => Fin.cons z.2 rest))

end Guide
end
end FormalProof4FHE.HasteBoots.HayateGuide
