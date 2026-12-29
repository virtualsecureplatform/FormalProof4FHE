module
public import FormalProof4FHE.HasteBoots.HayateAuthenticated
public import FormalProof4FHE.HasteBoots.HayateBound

@[expose] public section
/-!
# Replacing received-word acceptance with multiproof checks

Only the realized opening stage must be backed by the packet. The
opening uses the suffix of the very same tapes used by the role.
This step obtains the base-field condition from the source rows.
The public linear-map checks and typed request registration remain
explicit. A reciprocal retry can finish the role without accepting
the opening.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommitted

open HayateProfiles (Tape)
open HayateAuthenticated (Main Key)
open HayateStage (Stage mainBill keyBill)
open HayateVerification (Check)
open HayateRole (Role Result)
open HayateRepresentable (serial mapped)
open HayateCertified (Certificate)
open HayateCircuit (Reading Claim)
open HayateDecoding (Submission)
open HayateRolePrefix (Seen)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateExecution (bill)
open WhirMultiProof (Cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open InputIndexedOracle (Input)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23000

structure Packet (d r : ℕ) (bs : List Bool) where
  stage : Stage d r bs
  loss : Cache → Prop
  check : Check stage.verify loss
  base : HayateBase.overBase stage.code stage.ys

variable {prof : Protocol16BlowupProfile} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {X Y D P : Type} {W : QReg → Type}

def main (m : Main prof r) : Packet 18 r (mainBill r) :=
  ⟨m.stage,m.loss,m.check,m.overBase⟩

def key (small : k ≤ 1024) (v : Key prof k) : Packet 11 (26*k+13) keyBill :=
  ⟨v.stage small,v.loss,v.check small,v.overBase small⟩

variable (a : Role r d g j n bs X Y xs ys) (raw : List Tape)

def suffix (_ : Role r d g j n bs X Y xs ys) (l : List Tape) :=
  ((l.drop xs.length).drop (HayateGkr.calls j n).length).drop ys.length

theorem opened :
    (a.play.run raw).opened = (a.received (a.play.run raw)).stage.verify.run (suffix a raw) := by
  unfold Role.received Role.play suffix HayateRole.calls
  rw [serial,serial,serial,mapped]

variable (u : Packet d r bs) (final : Cache)

def response : Result X Y j n :=
  { a.play.run raw with opened := u.check.verify final (suffix a raw) }

/-- The component checks and the opened batch refer to the same stage. -/
def matched :=
  let z := a.play.run raw
  u.stage = (a.received z).stage ∧ a.early.linked z.x u.stage ∧ (a.late z.x z.out).linked z.y u.stage

theorem linked (agree : matched a raw u) : a.linked (a.play.run raw) := by
  obtain ⟨eq,first,last⟩ := agree
  unfold Role.linked
  dsimp only
  rw [← eq]
  exact ⟨u.base,first,last⟩

theorem stage_ok (agree : matched a raw u) (safe : ¬ u.loss final)
    (ok : (response a raw u final).opened) : (a.play.run raw).opened := by
  rw [opened,← agree.1]
  exact u.check.accept safe ok

theorem accepts (agree : matched a raw u) (safe : ¬ u.loss final)
    (ok : a.accepts (response a raw u final)) : a.accepts (a.play.run raw) := by
  rcases ok with retry|⟨first,tree,term,last,h⟩
  · exact Or.inl retry
  exact Or.inr ⟨first,tree,term,last,stage_ok a raw u final agree safe h⟩

variable {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {read : Reading v goal} {s : Seen v} (sub : Submission D W s) (cert : Certificate read)
    (bytes : D → Input) (t : Transcript D W (bill v)) (f : D → Tape) (l : Leaf W) (c : Claim k)

def checked :=
  let x := sub.submit f l
  let tapes := t.schedule.raw f l
  let z := response (v x) tapes u final
  sub.displayed bytes t f l ∧ (v x).accepts z ∧ matched (v x) tapes u ∧ cert.verified x z c

theorem refines (ok : checked u final sub cert bytes t f l c) (safe : ¬ u.loss final) :
    sub.checked bytes t f l cert c := by
  obtain ⟨shown,pass,agree,reg⟩ := ok
  exact ⟨shown,accepts _ _ _ _ agree safe pass,linked _ _ _ agree,reg⟩

end
end FormalProof4FHE.HasteBoots.HayateCommitted
