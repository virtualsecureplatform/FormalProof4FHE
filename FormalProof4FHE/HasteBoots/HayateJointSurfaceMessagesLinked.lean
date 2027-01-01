module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPattern

@[expose] public section
/-! Follow the lookup child through terminal source publication, checkpoint and finish. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 1024

open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustTokens (Token)
open HayatePayload (Stream fields)
open HayatePackedMessages (Offset)
open HayateRustPrime (firstTag roundTag)
open HayateRustGkr (multiplicities)
namespace Caller.Messages
open Accounting (spent spent_append queries)
variable {key : String} {ts us vs pre post body : List Token} {t : Token}
    {d m r e n s slot h : ℕ} {root page : Stream} {a b data : Bytes}
    {state : Buffer} {o : Offset}
open HayateRustGkr (sourceName expanded)
variable {flat sources : Bytes} {inner : Stream}
/-- The linked child processes ordinary message and challenge operations
until it posts the terminal source vector and closes the parent link. -/
def interior : Token → Prop
  | .append .. | .bytes .. => True
  | .field label _ _ => label ≠ HayateFlow.identity
  | _ => False

def closing (sources : Bytes) : List Token :=
  [.append (utf8 sourceName) sources,.snapshot true,.finish]

def linked (data flat : Bytes) (body : List Token) (sources : Bytes) :=
  enter data flat ++ body ++ closing sources

theorem interior_step (clean : interior t) :
    queries t ≤ 2*Draws.cost t ∧
      ∃ next, (Buffer.nested root inner).push t = .nested root next := by
  cases t with
  | append a b => exact ⟨le_refl _,_,rfl⟩
  | field a n zs =>
    change a ≠ HayateFlow.identity at clean
    exact ⟨by simp [queries,Draws.cost,clean],_,rfl⟩
  | bytes a n b => exact ⟨by change 1 ≤ 2;decide,_,rfl⟩
  | _ => contradiction

theorem interior_run (clean : ∀ t ∈ body, interior t) :
    spent body ≤ 2*Draws.count body ∧
      ∃ next, (Buffer.nested root inner).final body = .nested root next := by
  induction body generalizing inner with
  | nil => exact ⟨le_refl _,_,rfl⟩
  | cons t tail ih =>
    obtain ⟨paid,z,step⟩ := interior_step (root := root) (inner := inner)
      (clean t List.mem_cons_self)
    obtain ⟨cost,next,finish⟩ := ih (inner := z) (fun u hu => clean u (List.mem_cons_of_mem t hu))
    constructor
    · change queries t + spent tail ≤ 2*(Draws.cost t + Draws.count tail)
      omega
    change ∃ next, ((Buffer.nested root inner).push t).final tail = .nested root next
    rw [step]
    exact ⟨next,finish⟩

theorem linked_count :
    Draws.count (linked data flat body sources) = Draws.count body := by
  rw [linked,count_append,count_append,count_enter,Nat.zero_add]
  rfl

theorem linked_spent (clean : ∀ t ∈ body, interior t) :
    spent (linked data flat body sources) ≤ 2*Draws.count body + 6 := by
  have le := (interior_run (root := []) (inner := []) clean).1
  rw [linked,spent_append,spent_append]
  change 4 + spent body + 2 ≤ _
  omega

def announced (root : Stream) (data flat : Bytes) : Stream :=
  (root ++ [⟨1,utf8 multiplicities,data⟩]) ++ [⟨1,utf8 expanded,flat⟩]

theorem linked_parent (clean : ∀ t ∈ body, interior t) :
    (Buffer.top root).final (linked data flat body sources) =
      .top (announced root data flat) := by
  rw [linked,Buffer.final_append,Buffer.final_append]
  let page := ((Buffer.top root).final (enter data flat)).inner
  obtain ⟨_,next,eq⟩ := interior_run (root := announced root data flat) (inner := page) clean
  change ((Buffer.nested (announced root data flat) page).final body).final _ = _
  rw [eq]
  rfl
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
