module
public import FormalProof4FHE.HasteBoots.HayateStreamField
public import FormalProof4FHE.HasteBoots.HayateFinitePath

@[expose] public section
/-!
# Adaptive programs using fixed reads and the native field loop

A program may compute locally, request any finite byte count,
or collect a vector of canonical coefficients with no retry
cap. Each continuation returns either a state or rejection.
A nonterminating field request cannot lead to acceptance.
-/
namespace FormalProof4FHE.HasteBoots.HayateReaderProgram

open InputIndexedOracle (Byte Input World shake)
open HayateWire (Bounded contents)
open HayateByteDomain (bounded)
open HayateFieldRequest (address)
open HayateXofReader (Stream Verifier run)
open HayateFinitePath (Local Finite Reads)
open NativeTranscript (Transcript)
open NativeFieldVector (State)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

inductive Step (m : ℕ) (S : Type) where
  | pure (z : Option S)
  | get (x : Bounded m) (n : ℕ) (next : Input → Option S)
  | field (s : Transcript) (a : Input) (n : ℕ)
      (fits : (address s a n).length ≤ m) (next : State → Option S)

abbrev Program (m : ℕ) (S : Type) := ℕ → S → Step m S

variable {m : ℕ} {S Z : Type}

def chunk (n : ℕ) (b : Stream) := List.ofFn fun j : Fin n => b j.val

def Step.ask : Step m S → Option (Bounded m)
  | .pure _ => none
  | .get x _ _ => some x
  | .field s a n h _ => some (bounded (address s a n) h)

def Step.advance : Step m S → Option Stream → Option S
  | .pure z, _ => z
  | .get _ n next, some b => next (chunk n b)
  | .field s a n _ next, some b => (HayateStreamField.finish s a n b).bind next
  | _, none => none

def Step.execute (u : Step m S) (w : World) :=
  u.advance (u.ask.map fun x => shake w (contents x))

theorem fixed (x : Bounded m) (w : World) (n : ℕ) (next : Input → Option S) :
    (Step.get x n next).execute w = next (InputIndexedOracle.bytes w (contents x) 0 n) := by
  simp [Step.execute,Step.ask,Step.advance,chunk,InputIndexedOracle.bytes]
  apply congrArg next
  apply congrArg List.ofFn
  funext i
  simp [InputIndexedOracle.block]

theorem field (s : Transcript) (a : Input) (n : ℕ) (h : (address s a n).length ≤ m)
    (next : State → Option S) (w : World) :
    (Step.field s a n h next).execute w = (HayateStreamField.read w s a n).bind next := by
  have eq : contents (bounded (address s a n) h) = address s a n := List.ofFn_get _
  simp only [Step.execute,Step.ask,Step.advance,Option.map_some,eq,HayateStreamField.read]

theorem Step.finite (u : Step m S) (b : Stream) (h : u.advance (some b) ≠ none) :
    ∃ l, ∀ a : Stream, (∀ i < l, a i = b i) → u.advance (some a) = u.advance (some b) := by
  cases u with
  | pure z => exact ⟨0,fun _ _ => rfl⟩
  | get x n next =>
    refine ⟨n,?_⟩
    intro a ha
    have eq : chunk n a = chunk n b :=
      congrArg List.ofFn (funext fun i : Fin n => ha i.val i.isLt)
    rw [advance,advance,eq]
  | field s label n fit next =>
    cases e : HayateStreamField.finish s label n b with
    | none => simp [advance,e] at h
    | some r =>
      obtain ⟨l,f⟩ := HayateStreamField.finite _ _ _ e
      refine ⟨l,fun a ha => ?_⟩
      rw [advance,advance,e,f a ha]

variable (p : Program m S) (w : World) (s : Option S) (j : ℕ)

def atStep (i : ℕ) : Option S → Step m S
  | some z => p i z
  | none => .pure none

def machine : Verifier m (Option S) where
  ask i z := (atStep p i z).ask
  advance i z := (atStep p i z).advance

theorem step :
    run (machine p) w s (j+1) = (atStep p j (run (machine p) w s j)).execute w := rfl

theorem finite (yes : run (machine p) w s j ≠ none) : Finite (machine p) w s j := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    rw [step] at yes
    have alive : run (machine p) w s j ≠ none := by
      intro e
      rw [e] at yes
      exact yes rfl
    intro i hi
    by_cases h : i < j
    · exact ih alive i h
    have e : i = j := by omega
    subst i
    let u := atStep p j (run (machine p) w s j)
    intro x hx
    change u.ask = some x at hx
    change u.execute w ≠ none at yes
    rw [Step.execute,hx,Option.map_some] at yes
    exact u.finite _ yes

theorem reads (init : Z → Option S) (accept : Option S → Prop) (reject : ¬ accept none) :
    Reads (machine p) j init accept := by
  intro y z h
  exact finite _ _ _ _ (fun e => reject (e ▸ h))

theorem finishes (init : Z → Option S) (accept : Option S → Prop) (reject : ¬ accept none)
    {C : Type} (claim : Option S → C) :
    HayateFiniteRead.Finishes (machine p) j init accept claim :=
  HayateFinitePath.finishes _ _ _ _ _ (reads p j init accept reject)

end
end FormalProof4FHE.HasteBoots.HayateReaderProgram
