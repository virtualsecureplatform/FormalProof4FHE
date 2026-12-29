module
public import FormalProof4FHE.HasteBoots.HayateExecution
public import FormalProof4FHE.HasteBoots.HayateAffine

@[expose] public section
/-!
# Using public layout checks at the opening actually reached

Public rows are checked against the received codeword. The remaining
public tests use only the input maps, slot addresses, verifier messages
and public statement. No reconstructed candidate occurs in the check.
The proof needs a common list only at the stage reached by the replay.
-/
namespace FormalProof4FHE.HasteBoots.HayateCertified

open InputIndexedOracle (Input)
open HayateProfiles (Tape)
open HayateRole (Role Result)
open HayateCircuit (Claim Reading)
open HayateAffine (Public agrees pinnedRows)
open HayateRouting (native)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateSecurity (Check Sound)
open HayateExecution (bill Replay stoppedEarly)
open HayateDispatch (Plan)
open HayatePartial (matchedAt)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 21000

variable {D P X Y : Type} {W : QReg → Type} {k r d g j n : ℕ}
    {bs xs ys : List Bool} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys} {read : Reading v goal}

structure Certificate (read : Reading v goal) where
  check : Public r → P → X → Claim k → Prop
  proves : ∀ pub a x c, check pub a x c →
    (∀ u ∈ (v a).pool.list, native d u ∧ agrees d u pub) → read.registered a x c

namespace Certificate
variable (cert : Certificate read) (a : P) (z : Result X Y j n) (c : Claim k)

def verified :=
  let stage := ((v a).received z).stage
  ∃ pub : Public r, pinnedRows d pub stage.code stage.ys ∧ cert.check pub a z.x c

theorem registered (link : (v a).linked z) (checked : cert.verified a z c) :
    read.registered a z.x c := by
  obtain ⟨pub,keys,ok⟩ := checked
  apply cert.proves _ _ _ _ ok
  intro u mem
  have member := (v a).same z.x z.out z.y
  rw [← member] at mem
  exact ⟨HayateRouting.native_of link.1 mem,HayateAffine.fromCode d u keys mem⟩

def complete (p : Replay D W v) (bytes : D → Input) (t : Transcript D W (bill v))
    (f : D → Tape) (l : Leaf W) (claim : Claim k) :=
  let x := p.submit f l
  let y := t.schedule.output p.program f l
  p.covered bytes t f l ∧ (v x).accepts y ∧ (v x).linked y ∧ cert.verified x y claim

theorem refines (p : Replay D W v) (bytes : D → Input) (t : Transcript D W (bill v))
    (f : D → Tape) (l : Leaf W) (claim : Claim k) (ok : cert.complete p bytes t f l claim) :
    p.complete bytes t f l read claim :=
  ⟨ok.1,ok.2.1,ok.2.2.1,cert.registered _ _ _ ok.2.2.1 ok.2.2.2⟩

end Certificate

variable {P' X' Y' : Type} {r' d' g' j' n' : ℕ} {bs' xs' ys' : List Bool}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    (p : Plan D W (bill v) (bill w)) (a : Replay D W v) (b : Replay D W w)
    (left : Certificate main) (right : Certificate key)

def accepted : Check D W k := fun f l c =>
  stoppedEarly p f l ∨ ((∀ i, matchedAt p i f l) ∧
    left.complete a p.encode p.first f l c ∧ right.complete b p.encode p.second f l c)

theorem refines (f : D → Tape) (l : Leaf W) (c : Claim k) (ok : accepted p a b left right f l c) :
    HayateExecution.accepted p a b main key f l c := by
  rcases ok with stop|⟨headers,first,second⟩
  · exact Or.inl stop
  exact Or.inr ⟨headers,left.refines a p.encode p.first f l c first,
    right.refines b p.encode p.second f l c second⟩

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)

theorem sound (proof : Sound I adv ρ (HayateExecution.accepted p a b main key)) :
    Sound I adv ρ (accepted p a b left right) := by
  intro c
  refine (HayateReplay.success_mono I adv ρ _ _ ?_).trans (proof c)
  exact fun f l ok => ⟨refines p a b left right f l _ ok.1,ok.2⟩

end
end FormalProof4FHE.HasteBoots.HayateCertified
