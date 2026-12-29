module
public import FormalProof4FHE.HasteBoots.HayateReader

@[expose] public section
/-!
# Two roles on framed inputs with partial verification

A plan builds the oracle requests from earlier answers, the leaf
and the side oracle. A fixed reader at each slot may cover more
answers than the actual test. Complete paths require public
registration and linked openings. The event for a sampler failure
in the second role refers only to its reached slot. No causal,
disjointness or uniqueness assumption on child tags is needed.
-/
namespace FormalProof4FHE.HasteBoots.HayateExecution

open InputIndexedOracle (Input)
open HayateAddress (Leaf Program)
open HayateRole (Role Result calls)
open HayateCircuit (Claim Reading)
open HayateNative
open HayateHalting (Fits batch single)
open HayateSecurity (Event Check Sound)
open HayateOrder (Transcript)
open HayateProfiles (Tape)
open HayateDispatch (Plan)
open HayatePartial (stopped matchedAt supportedAt)
open HayateReader (Reader)
open HayateReplay (split_success)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {D P X Y : Type} {W : QReg → Type} {k r d g j n h : ℕ}
    {bs xs ys ms ks : List Bool} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys}

abbrev bill (_ : P → Role r d g j n bs X Y xs ys) := calls j n d bs xs ys

structure Replay (D : Type) (W : QReg → Type) (v : P → Role r d g j n bs X Y xs ys) where
  submit : (D → Tape) → Leaf W → P
  reader : Reader D (bill v)

namespace Replay
variable (a : Replay D W v) (bytes : D → Input) (t : Transcript D W (bill v))
    (f : D → Tape) (l : Leaf W)

def program : Program D (Result X Y j n) W (bill v) := fun g z => (v (a.submit g z)).play

def covered := ∀ i y, (t.schedule.test a.program i f l).bad y →
  (a.reader.read i (t.schedule.frozen i f) (bytes (t.query i f l))).bad y

def complete (read : Reading v goal) (c : Claim k) :=
  let x := a.submit f l
  let z := t.schedule.output a.program f l
  a.covered bytes t f l ∧ (v x).accepts z ∧ (v x).linked z ∧ read.registered x z.x c

theorem recover (read : Reading v goal) (c : Claim k) (ok : a.complete bytes t f l read c)
    (clean : ∀ i, ¬ a.reader.hit bytes t i f l) : goal c := by
  obtain ⟨explained,pass,linked,reg⟩ := ok
  have safe : HayateChecks.Safe (t.schedule.log a.program f l) := by
    rintro y bad ⟨i,rfl,rfl⟩ lost
    exact clean i (Or.inr (explained i _ lost))
  exact read.recover _ _ _ reg ((v (a.submit f l)).recover _ safe
    (t.schedule.recorded a.program f l) linked pass)

end Replay

/-- A main sampler failure needs no key data. At a failed key draw the
    slot alone determines which parent seed and headers are checked. -/
def stoppedEarly (p : Plan D W ms ks) : Event D W := fun f l =>
  p.link.repeated f l ∨ (∃ i, stopped p.encode p.first i f l) ∨
    (∃ i, matchedAt p i f l ∧ stopped p.encode p.second i f l)

variable {P' X' Y' : Type} {r' d' g' j' n' : ℕ} {bs' xs' ys' : List Bool}
    {w : P' → Role r' d' g' j' n' bs' X' Y' xs' ys'}
    (p : Plan D W (bill v) (bill w)) (a : Replay D W v) (b : Replay D W w)
    (main : Reading v (@Claim.main k)) (key : Reading w (@Claim.key k))

def accepted : Check D W k := fun f l c =>
  stoppedEarly p f l ∨ ((∀ i, matchedAt p i f l) ∧ a.complete p.encode p.first f l main c ∧
    b.complete p.encode p.second f l key c)

theorem charge (unique : Function.Injective p.encode) (f : D → Tape) (l : Leaf W) (c : Claim k)
    (ok : accepted p a b main key f l c) (bad : HayateSecurity.fails c) :
    p.link.repeated f l ∨ a.reader.mainLoss p.encode p.first f l ∨
      b.reader.keyLoss p.encode p.second f l := by
  by_cases fresh : p.link.repeated f l
  · exact Or.inl fresh
  right
  rcases ok with (same|⟨i,early⟩|⟨i,headers,late⟩)|⟨headers,left,right⟩
  · exact (fresh same).elim
  · exact Or.inl ⟨i,a.reader.stopped_hit p.encode p.first i f l unique early⟩
  · exact Or.inr ⟨i,supportedAt f l p i headers fresh,
      b.reader.stopped_hit p.encode p.second i f l unique late⟩
  by_cases lost : a.reader.mainLoss p.encode p.first f l
  · exact Or.inl lost
  right
  by_contra clean
  apply HayateSecurity.no_failure c _ _ bad
  · exact a.recover p.encode p.first f l main c left (fun i h => lost ⟨i,h⟩)
  exact b.recover p.encode p.second f l key c right
    (fun i h => clean ⟨i,supportedAt f l p i (headers i) fresh,h⟩)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include hq hQ qt qt'

theorem sound (unique : Function.Injective p.encode) (m : Fits (bill v)) (s : Fits (bill w)) :
    Sound I adv ρ (accepted p a b main key) := by
  intro c
  let loss : Event D W := fun f l => a.reader.mainLoss p.encode p.first f l ∨
    b.reader.keyLoss p.encode p.second f l
  refine (split_success I adv ρ _ p.link.repeated loss
    (fun f l h => charge p a b main key unique f l _ h.1 h.2)).trans ?_
  refine (add_le_add (HayateSeeds.two I adv ρ hq hQ qt qt' p.link.gkr p.link.pcs)
    ((split_success I adv ρ loss _ _ (fun _ _ h => h)).trans ?_)).trans HayateSequential.margin
  exact add_le_add (a.reader.main p.encode p.first I adv ρ hq hQ qt qt' m p.causal)
    (b.reader.key p.encode p.second I adv ρ hq hQ qt qt' s)

theorem protocol16 (u : Batch)
    (plan : Plan D W (bill (fusedRole (g := g) u)) (bill (keyRole (g := h) u)))
    (unique : Function.Injective plan.encode)
    (rot : Replay D W (fusedRole (g := g) u)) (sw : Replay D W (keyRole (g := h) u)) :
    Sound I adv ρ (accepted plan rot sw (HayateCircuit.fused u) (HayateCircuit.switching u)) :=
  sound plan rot sw _ _ I adv ρ hq hQ qt qt' unique (batch u).1 (batch u).2.2

theorem protocol17 (u : Batch)
    (plan : Plan D W (bill (prefixRole (g := g) u)) (bill (keyRole (g := h) u)))
    (unique : Function.Injective plan.encode)
    (rot : Replay D W (prefixRole (g := g) u)) (sw : Replay D W (keyRole (g := h) u)) :
    Sound I adv ρ (accepted plan rot sw (HayateCircuit.prefixLayout u) (HayateCircuit.switching u)) :=
  sound plan rot sw _ _ I adv ρ hq hQ qt qt' unique (batch u).2.1 (batch u).2.2

theorem one16
    (plan : Plan D W (bill (HayateSingle.fused (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective plan.encode)
    (rot : Replay D W (HayateSingle.fused (g := g)))
    (sw : Replay D W (HayateSingle.switching (g := h))) :
    Sound I adv ρ (accepted plan rot sw HayateSingle.main16 HayateSingle.key) :=
  sound plan rot sw _ _ I adv ρ hq hQ qt qt' unique single.1 single.2.2

theorem one17
    (plan : Plan D W (bill (HayateSingle.prefixed (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective plan.encode)
    (rot : Replay D W (HayateSingle.prefixed (g := g)))
    (sw : Replay D W (HayateSingle.switching (g := h))) :
    Sound I adv ρ (accepted plan rot sw HayateSingle.main17 HayateSingle.key) :=
  sound plan rot sw _ _ I adv ρ hq hQ qt qt' unique single.2.1 single.2.2

end
end FormalProof4FHE.HasteBoots.HayateExecution
