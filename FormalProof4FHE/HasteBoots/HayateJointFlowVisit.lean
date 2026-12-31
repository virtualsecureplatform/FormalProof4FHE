module
public import FormalProof4FHE.HasteBoots.HayateJointFlowSingle

@[expose] public section
/-! Index an actual Rust challenge by the number of effective
requests in the preceding tokens. The current cursor identifies the parked parent. -/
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

abbrev Park := Option (Transcript × Bytes)

inductive Visit (W : World) : Cursor → List Token → ℕ → Bytes → Park → Prop where
  | first {x y t ts xs key} (e : HayateRustTokens.Event W x t y xs)
      (one : HayateCallList.effective xs = [key]) : Visit W x (t::ts) 0 key x.parent
  | later {x y t ts xs j key p} (e : HayateRustTokens.Event W x t y xs)
      (next : Visit W y ts j key p) :
      Visit W x (t::ts) ((HayateCallList.effective xs).length + j) key p

theorem visit (run : Trace W x ts y xs) (h : Seen enc log x here)
    (record : Logged enc log W xs) (atKey : (HayateCallList.effective xs)[j]? = some a) :
    ∃ p, Visit W x ts j a p ∧ Snapshot enc log p a (here ++ (HayateCallList.effective xs).take j) := by
  induction run generalizing j here with
  | nil => simp [HayateCallList.effective] at atKey
  | @cons x mid dst t tail first rest e later ih =>
    have parts : HayateCallList.effective (first ++ rest) =
        HayateCallList.effective first ++ HayateCallList.effective rest := List.filter_append _ _
    rw [parts] at atKey ⊢
    by_cases early : j < (HayateCallList.effective first).length
    · rw [List.getElem?_append_left early] at atKey
      rcases entry e h with none|⟨key,one,snap⟩
      · rw [none] at early
        exact False.elim (Nat.not_lt_zero _ early)
      rw [one] at early atKey
      have zero : j = 0 := by simpa using early
      subst j
      cases Option.some.inj atKey
      rw [List.take_zero,List.append_nil]
      exact ⟨_,.first e one,snap⟩
    have le := Nat.le_of_not_lt early
    rw [List.getElem?_append_right le] at atKey
    have now := step e h (fun k hk => record _ (List.mem_append_left _ hk))
    obtain ⟨p,arrive,page⟩ :=
      ih now.1 (fun k hk => record _ (List.mem_append_right _ hk)) atKey
    refine ⟨p,?_,?_⟩
    · have v := Visit.later e arrive
      rwa [Nat.add_sub_of_le le] at v
    rw [List.take_append,List.take_of_length_le le,←List.append_assoc]
    exact page

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
