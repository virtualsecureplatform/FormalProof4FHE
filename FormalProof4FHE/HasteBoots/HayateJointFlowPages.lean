module
public import FormalProof4FHE.HasteBoots.HayateJointFlowLinks

@[expose] public section
/-! A record of all challenge pages for a contiguous portion
of a circuit execution, including the earlier requests on the same parent. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields
open NativeRootMessage (Digest)
open Wire (Bytes)
open NativeBatch (History append_link drawLog)
open HayateConsistency (Log)
open InputIndexedOracle (World block)
open HayateHistory (Event Page frames scan cost emit localKeys isChild)
open HayateParent (decoded)
open HayateChildren (effective)
open NativeChildSeedView (HasHeader)
open NativeTranscript (Transcript utf8 absorb appendBytes challengeBytes requestInput
  finishField forkChild finishLinkedChild)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateAncestry (seedInput finishInput)
open HayateRustTokens (Token Trace)
open HayateFlow (Cursor identity)
open HayateDomains (challenge framed)
open NativeFieldVector (State)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace CircuitFlow
variable {X : Type} {enc : X ↪ Bytes} {log : Log X}
    {n j : ℕ} {es : List Event} {s t owner : Transcript} {W : World}
    {here xs ys : List Bytes} {k : Fin 9} {a b : Bytes} {x y z : Cursor}
    {ts : List Token} {token : Token} {park : Option (Transcript × Bytes)}

def Pages (enc : X ↪ Bytes) (log : Log X) (here xs : List Bytes) :=
  ∀ (j : ℕ) (key : Bytes), xs[j]? = some key →
    ∃ p, Journal.Written enc log key p ∧ p.keys = here ++ xs.take (j+1)

namespace Pages

theorem empty : Pages enc log here [] := by simp [Pages]

theorem one (h : ∃ p, Journal.Written enc log a p ∧ p.keys = here ++ [a]) :
    Pages enc log here [a] := by
  rintro (_|j) key hk
  · cases Option.some.inj hk
    exact h
  simp at hk

theorem append (h : Pages enc log here xs) (g : Pages enc log (here ++ xs) ys) :
    Pages enc log here (xs ++ ys) := by
  intro j key hk
  by_cases early : j < xs.length
  · rw [List.getElem?_append_left early] at hk
    rw [List.take_append_of_le_length early]
    exact h j key hk
  have le := Nat.le_of_not_lt early
  rw [List.getElem?_append_right le] at hk
  obtain ⟨p,read,eq⟩ := g _ key hk
  refine ⟨p,read,?_⟩
  rw [List.take_append,List.take_of_length_le (by omega : xs.length ≤ j+1),
    show j+1-xs.length = j-xs.length+1 by omega,eq,List.append_assoc]

end Pages

/-- Only framed digest calls can link history pages. Other circuit
inputs still count toward the verifier's query budget. -/
def retained (key : Bytes) := key.head? = some 0 ∧ ¬challenge key

def Logged (enc : X ↪ Bytes) (log : Log X) (W : World) (xs : List Bytes) :=
  ∀ key ∈ xs, retained key → Journal.held enc log key (block W key 0 64)

abbrev Seen (enc : X ↪ Bytes) (log : Log X) (x : Cursor) (here : List Bytes) :=
  Watching enc log x.children x.parent x.current here

def Reached (enc : X ↪ Bytes) (log : Log X) (y : Cursor) (here xs : List Bytes) :=
  Seen enc log y (here ++ HayateCallList.effective xs) ∧
  Pages enc log here (HayateCallList.effective xs)

theorem stayed (h : Seen enc log y here) (none : HayateCallList.effective xs = []) :
    Reached enc log y here xs := by
  rw [Reached,none,List.append_nil]
  exact ⟨h,Pages.empty⟩

theorem only (h : Seen enc log y here) (none : ¬challenge a) :
    Reached enc log y here [a] := stayed h (by simp [HayateCallList.effective,none])

theorem Reached.append (h : Reached enc log y here xs)
    (g : Reached enc log z (here ++ HayateCallList.effective xs) ys) :
    Reached enc log z here (xs ++ ys) := by
  have eq : HayateCallList.effective (xs ++ ys) =
      HayateCallList.effective xs ++ HayateCallList.effective ys := List.filter_append _ _
  rw [Reached,eq,←List.append_assoc]
  exact ⟨g.1,h.2.append g.2⟩

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
