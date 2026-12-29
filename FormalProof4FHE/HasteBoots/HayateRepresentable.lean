module
public import FormalProof4FHE.HasteBoots.HayateAnnotations

@[expose] public section
/-!
# Representability along the actual interaction

For sequential scripts, a representation of the first block and
of the selected continuation suffice. No unvisited continuation
has to have a representation. In particular, at an opening the
packet has to give the stage determined by the earlier responses.
-/
namespace FormalProof4FHE.HasteBoots.HayateRepresentable

open HayateScript (Script)
open HayateProfiles (Tape)
open HayateGuide (Guide)
open HayatePresentation (View)
open HayateKnowledge (History)
open HayateInteraction (Game)
open HayateCircuit (Claim)
open HayateAnnotations (representable)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

variable {A B M P Q : Type} {bs cs : List Bool} {k : ℕ}

theorem taken (a : Script A bs) (raw : List Tape) (i : ℕ) (enough : bs.length ≤ i) :
    a.run (raw.take i) = a.run raw := by
  induction a generalizing raw i with
  | done => rfl
  | ask t _ next ih =>
    cases i with
    | zero => simp at enough
    | succ i =>
      cases raw with
      | nil => rfl
      | cons x xs => exact ih x xs i (Nat.le_of_succ_le_succ enough)

theorem serial (a : Script A bs) (f : A → Script B cs) (raw : List Tape) :
    (a.bind f).run raw = (f (a.run raw)).run (raw.drop bs.length) := by
  induction a generalizing raw with
  | done => rfl
  | ask t _ next ih =>
    cases raw with
    | nil =>
      have h := ih 0 []
      rw [List.drop_nil] at h ⊢
      exact h
    | cons x xs => exact ih x xs

theorem mapped (a : Script A bs) (f : A → B) (raw : List Tape) :
    (a.map f).run raw = f (a.run raw) := by
  induction a generalizing raw with
  | done => rfl
  | ask t _ next ih =>
    cases raw with
    | nil => exact ih 0 []
    | cons x xs => exact ih x xs

variable {play : P → Script A bs} (u : View play)

def offered (p : P) (raw : List Tape) :=
  ∀ i, i < bs.length → ∃ x, u.shows p (raw.take i) x

theorem direct (g : Guide play) (p : P) (raw : List Tape) :
    offered (View.direct g) p raw :=
  fun _ _ => ⟨_,rfl⟩

theorem represented (f : Q → P) (g : Guide (fun q => play (f q))) (p : P)
    (raw : List Tape) (found : ∃ q, f q = p) :
    offered (View.represented f g (play := play)) p raw := by
  obtain ⟨q,rfl⟩ := found
  exact fun _ _ => ⟨_,q,rfl,rfl⟩

theorem bind (next : P → A → Script B cs)
    (v : View (fun z : P × A => next z.1 z.2)) (p : P) (raw : List Tape)
    (full : (bs ++ cs).length ≤ raw.length) (first : offered u p raw)
    (second : offered v (p,(play p).run raw) (raw.drop bs.length)) :
    offered (u.bind next v) p raw := by
  intro i hi
  rw [List.length_append] at hi full
  by_cases before : i < bs.length
  · obtain ⟨x,hx⟩ := first i before
    exact ⟨.inl x,by simp only [List.length_take]; omega,hx⟩
  have late := le_of_not_gt before
  obtain ⟨x,hx⟩ := second (i-bs.length) (by omega)
  refine ⟨.inr x,by simp only [List.length_take]; omega,?_⟩
  rwa [taken _ _ _ late,List.drop_take]

theorem on_history (a : Game M A k bs) (s : HayateAnnounce.Schema a)
    (c : Claim k) (h : History M) (size : h.length = bs.length)
    (ok : offered s (c,h) (Game.answers h)) : representable a s c h := by
  intro i
  simp only [Game.answers,List.map_take]
  exact ok i.val (i.isLt.trans_eq size)

end
end FormalProof4FHE.HasteBoots.HayateRepresentable
