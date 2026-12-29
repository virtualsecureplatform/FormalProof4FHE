module
public import FormalProof4FHE.HasteBoots.HayateCommands

@[expose] public section
/-!
# A successful step extends the native execution

The intermediate state has exactly one outstanding field
receipt. The next step always consumes it, and the two calls
together are one field operation in the native execution.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommandStep

open InputIndexedOracle (World Input bytes)
open NativeFieldVector (State)
open TranscriptFrame (lengthLimit)
open HayateReaderProgram (Step)
open HayateWire (contents)
open HayateByteDomain (bounded)
open HayateCommands (Command Driver Mode get collect command program)
open HayateFlow (Walk Cursor identity)
open HayateFieldRequest (address)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 23000

variable {S : Type} {m : ℕ} (w : World) (xs : List Input)

def Valid : Mode S → Prop
  | .ready c _ => Walk w xs c
  | .pending c a n r _ => ∃ l, xs = l ++ [address c.current a n] ∧ Walk w l c ∧
      a.length < lengthLimit ∧ n ≤ 548 ∧ (a = identity → n = 0) ∧
      HayateStreamField.read w c.current a n = some r

def calls (u : Step m (Mode S)) := (u.ask.map contents).toList

def Safe (u : Step m (Mode S)) :=
  ∀ z, u.execute w = some z → Valid w (xs ++ calls u) z

theorem rejected : Safe w xs (Step.pure (S := Mode S) (m := m) none) := by
  intro z h
  change none = some z at h
  contradiction

theorem localStep (z : Mode S) (ok : Valid w xs z) : Safe w xs (Step.pure (m := m) (some z)) := by
  intro y e
  change some z = some y at e
  obtain rfl := Option.some.inj e
  simpa only [calls,Step.ask,Option.map_none,Option.toList_none,List.append_nil] using ok

theorem fixed (x : Input) (n : ℕ) (f : Input → Mode S)
    (h : Valid w (xs ++ [x]) (f (bytes w x 0 n))) : Safe w xs (get m x n f) := by
  unfold HayateCommands.get
  split
  next fit =>
    have same : contents (bounded x fit) = x := List.ofFn_get _
    intro z e
    rw [HayateReaderProgram.fixed,same,Function.comp_apply] at e
    obtain rfl := Option.some.inj e
    simpa only [calls,Step.ask,Option.map_some,Option.toList_some,same] using h
  exact rejected _ _

theorem pending {c : Cursor} (h : Walk w xs c) (a : Input) (n : ℕ)
    (fit : a.length < lengthLimit) (len : n ≤ 548) (typed : a = identity → n = 0)
    (f : State → S) : Safe w xs (collect m c a n f) := by
  rw [collect]
  split
  next bound =>
    have same : contents (bounded (address c.current a n) bound) = address c.current a n :=
      List.ofFn_get _
    intro z e
    rw [HayateReaderProgram.field] at e
    cases out : HayateStreamField.read w c.current a n with
    | none => simp [out] at e
    | some r =>
      rw [out,Option.bind_some] at e
      obtain rfl := Option.some.inj e
      simp only [calls,Step.ask,Option.map_some,Option.toList_some,same]
      exact ⟨xs,rfl,h,fit,len,typed,out⟩
  exact rejected _ _

theorem ready {c : Cursor} (h : Walk w xs c) (u : Command S) :
    Safe w xs (command m c u) := by
  cases u with
  | reject => exact rejected _ _
  | next z => exact localStep _ _ _ h
  | hash x n other f => exact fixed _ _ _ _ _ (h.hash x other)
  | append a x fit len z => exact localStep _ _ _ (h.append a x fit len)
  | bytes a n fit len ordinary f => exact fixed _ _ _ _ _ (h.bytes a n fit len ordinary)
  | field a n fit len typed f => exact pending _ _ h a n fit len typed f
  | fork a x fit len z =>
    rw [command]
    split
    next e => exact fixed _ _ _ _ _ (h.fork a x fit len e.1 e.2)
    exact rejected _ _
  | finish z =>
    rw [command]
    cases e : c.parent with
    | none => exact rejected _ _
    | some p =>
      obtain ⟨p,a⟩ := p
      exact fixed _ _ _ _ _ (h.finish p a e)

theorem safe (p : Driver S) (i : ℕ) (z : Mode S) (h : Valid w xs z) :
    Safe w xs (program m p i z) := by
  cases z with
  | ready c z => exact ready _ _ h _
  | pending c a n r z =>
    obtain ⟨l,rfl,walk,fit,len,typed,ans⟩ := h
    unfold program
    apply fixed
    rw [List.append_assoc,List.singleton_append]
    exact walk.field a n r fit len typed ans

end
end FormalProof4FHE.HasteBoots.HayateCommandStep
