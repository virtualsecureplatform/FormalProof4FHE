module
public import FormalProof4FHE.HasteBoots.HayateCommandRun

@[expose] public section
/-!
# The caller's initial transcript survives the command program

A fork saves the parent including its seed reply. While running a
child the relevant input is that saved parent. A finish resumes it.
The field request and its separate receipt also preserve the prefix.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommandOrigin

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript absorb new)
open TranscriptFrame (lengthLimit)
open HayateReaderProgram (Step)
open HayateFlow (Cursor)
open HayateCommands (Command Driver Mode program verifier command)
open HayateCommandRun (begin)
open HayateXofReader (run)
open scoped Classical
noncomputable section
set_option maxRecDepth 18200
set_option maxHeartbeats 1300000

variable {S : Type} {m : ℕ} (w : World)

def root (c : Cursor) : Input :=
  match c.parent with
  | some (p,_) => p.input
  | none => c.current.input

def current : Mode S → Input
  | .ready c _ | .pending c _ _ _ _ => root c

def Preserved (x : Input) (s : Step m (Mode S)) :=
  ∀ u, s.execute w = some u → x <+: current u

theorem reject (x : Input) : Preserved w x (Step.pure (m := m) (S := Mode S) none) := by
  intro u eq
  change none = some u at eq
  contradiction

theorem localStep (x : Input) (u : Mode S) (ok : x <+: current u) :
    Preserved w x (Step.pure (m := m) (some u)) := by
  intro z eq
  change some u = some z at eq
  obtain rfl := Option.some.inj eq
  exact ok

theorem fixed (x a : Input) (n : ℕ) (f : Input → Mode S)
    (ok : ∀ b, x <+: current (f b)) :
    Preserved w x (HayateCommands.get m a n f) := by
  unfold HayateCommands.get
  split
  · intro z eq
    rw [HayateReaderProgram.fixed,Function.comp_apply] at eq
    obtain rfl := Option.some.inj eq
    exact ok _
  exact reject _ _

theorem extend (s : Transcript) (k : Fin 9) (a b : Input) :
    s.input <+: (absorb s k a b).input := List.prefix_append _ _

theorem active (c : Cursor) (s : Transcript) (h : c.current.input <+: s.input) (extra : ℕ) :
    root c <+: root (HayateFlow.drawn c s extra) := by
  simp only [root,HayateFlow.drawn]
  cases c.parent with
  | none => exact h
  | some p => exact List.prefix_refl _

theorem ready (c : Cursor) (u : Command S) : Preserved w (root c) (command m c u) := by
  cases u with
  | reject => exact reject _ _
  | next z => exact localStep _ _ _ (List.prefix_refl _)
  | hash => exact fixed _ _ _ _ _ (fun _ => List.prefix_refl _)
  | append a x _ _ z =>
    apply localStep
    exact active c _ (extend _ 1 a x) 0
  | bytes a n _ _ _ f =>
    apply fixed
    intro data
    exact active c _ ((extend _ _ _ _).trans (extend _ 3 a data)) 1
  | field a n _ _ _ f =>
    rw [command,HayateCommands.collect]
    split
    · intro z eq
      rw [HayateReaderProgram.field] at eq
      obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp eq
      obtain rfl := Option.some.inj e
      exact List.prefix_refl _
    exact reject _ _
  | fork a x _ _ z =>
    rw [command]
    split
    next h =>
      apply fixed
      intro data
      rw [show root c = c.current.input by simp only [root,h.1]]
      exact (extend _ 6 a x).trans ((extend _ _ _ _).trans (extend _ 3 HayateSeeds.label data))
    exact reject _ _
  | finish z =>
    rw [command]
    cases e : c.parent with
    | none => exact reject _ _
    | some p =>
      obtain ⟨p,a⟩ := p
      apply fixed
      intro data
      rw [show root c = p.input by simp only [root,e]]
      exact extend p 7 a data

theorem safe (xs : List Input) (p : Driver S) (i : ℕ) (z : Mode S)
    (h : HayateCommandStep.Valid w xs z) : Preserved w (current z) (program m p i z) := by
  cases z with
  | ready => exact ready _ _ _
  | pending c a n r u =>
    obtain ⟨_,_,_,_,_,_,eq⟩ := h
    have pending := (HayateFlow.header (c := c) eq).1
    unfold program
    apply fixed
    intro data
    apply active
    apply List.IsPrefix.trans _ (extend _ _ _ _)
    rw [pending]
    exact extend _ 4 _ _

variable (m : ℕ) (p : Driver S) (app : Input) (fit : app.length < lengthLimit)
    (main : app ≠ HayateChildren.app) (input : Digest × S) (steps : ℕ)
include fit main

theorem initial {u : Mode S} (h : run (verifier m p) w (begin app input) steps = some u) :
    (new app input.1).input <+: current u := by
  induction steps generalizing u with
  | zero =>
    change some (.ready (HayateFlow.start app input.1) input.2) = some u at h
    obtain rfl := Option.some.inj h
    exact List.prefix_refl _
  | succ i ih =>
    let t := run (verifier m p) w (begin app input) i
    change (HayateReaderProgram.atStep (program m p) i t).execute w = some u at h
    cases e : t with
    | none =>
      rw [e] at h
      change none = some u at h
      contradiction
    | some z =>
      rw [e] at h
      exact (ih e).trans (safe (m := m) w _ p i z
        (HayateCommandRun.valid m p app fit main w input i e) u h)

end
end FormalProof4FHE.HasteBoots.HayateCommandOrigin
