module
public import FormalProof4FHE.HasteBoots.HayateCertified
public import FormalProof4FHE.HasteBoots.HayateKeyMap
public import FormalProof4FHE.HasteBoots.HayateRotationMap

@[expose] public section
/-!
# Registered integrity with public wiring, for one to 1024 gates

The registration conditions check the layout of physical rows,
the addresses and coefficients of both sets of lookup jobs, the
public key codewords used for substitution, and the packed source
matrices. They contain no private digit or accumulator witness.
These checks describe correspondence to the modeled transcript.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublic

open HayateNative (Batch fusedRole prefixRole keyRole)
open HayateSecurity (Sound)
open HayateCertified (Certificate accepted)
open HayateExecution (bill Replay)
open HayateDispatch (Plan)
open HayateProfiles (Tape)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000

variable {g h : ℕ}

def fused (b : Batch) : Certificate (HayateCircuit.fused (g := g) b) where
  check pub a x c := ∀ i, HayateRotationMap.Fused pub a.shared.data (a.backend.registry x)
    (a.gates i) i (c.statement.gate i) (c.handoff i)
  proves := by
    intro pub a x c checked known u mem i
    exact HayateRotationMap.fused (checked i) (a.backend.address x) b.fits
      (known u mem).1 (known u mem).2

def prefixed (b : Batch) : Certificate (HayateCircuit.prefixLayout (g := g) b) where
  check pub a x c := ∀ i, HayateRotationMap.Prefix pub a.shared.data (a.backend.registry x)
    a.extra.mono (a.extra.finalSum i) i (c.statement.gate i) (c.handoff i)
  proves := by
    intro pub a x c checked known u mem i
    exact HayateRotationMap.prefixed (checked i) (a.backend.address x) b.fits
      (known u mem).1 (known u mem).2

def switching (b : Batch) : Certificate (HayateCircuit.switching (g := g) b) where
  check pub a x c := ∀ i, HayateKeyMap.Layout pub a.shared.data (a.backend.registry x)
    (a.input i) (a.extracts i) i (c.statement.gate i) (c.handoff i) (c.outputs i)
  proves := by
    intro pub a x c checked known u mem i
    exact HayateKeyMap.registered (checked i) (a.backend.address x) b.fits
      (known u mem).1 (known u mem).2

def single16 : Certificate (HayateSingle.main16 (g := g)) where
  check pub a x c := ∀ i, HayateRotationMap.Fused (k := 0) (e := 0) pub a.product.data (a.backend.registry x)
    a.gate i (c.statement.gate i) (c.handoff i)
  proves := by
    intro pub a x c checked known u mem i
    exact HayateRotationMap.fused (checked i) (a.backend.address x) le_rfl
      (known u mem).1 (known u mem).2

def single17 : Certificate (HayateSingle.main17 (g := g)) where
  check pub a x c := ∀ i, HayateRotationMap.Prefix (k := 0) (e := 0) pub a.product.data (a.backend.registry x)
    a.gate.mono (a.gate.finalSum i) i (c.statement.gate i) (c.handoff i)
  proves := by
    intro pub a x c checked known u mem i
    exact HayateRotationMap.prefixed (checked i) (a.backend.address x) le_rfl
      (known u mem).1 (known u mem).2

def singleKey : Certificate (HayateSingle.key (g := g)) where
  check pub a x c := ∀ i, HayateKeyMap.Layout (k := 0) (e := 0) pub a.product.data (a.backend.registry x)
    a.input a.extract i (c.statement.gate i) (c.handoff i) (c.outputs i)
  proves := by
    intro pub a x c checked known u mem i
    exact HayateKeyMap.registered (checked i) (a.backend.address x) le_rfl
      (known u mem).1 (known u mem).2

variable {D : Type} {W : QReg → Type} [Fintype D] [DecidableEq D]
    {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include hq hQ qt qt'

theorem protocol16 (b : Batch)
    (p : Plan D W (bill (fusedRole (g := g) b)) (bill (keyRole (g := h) b)))
    (unique : Function.Injective p.encode)
    (rot : Replay D W (fusedRole (g := g) b)) (sw : Replay D W (keyRole (g := h) b)) :
    Sound I adv ρ (accepted p rot sw (fused b) (switching b)) :=
  HayateCertified.sound p rot sw _ _ I adv ρ
    (HayateExecution.protocol16 I adv ρ hq hQ qt qt' b p unique rot sw)

theorem protocol17 (b : Batch)
    (p : Plan D W (bill (prefixRole (g := g) b)) (bill (keyRole (g := h) b)))
    (unique : Function.Injective p.encode)
    (rot : Replay D W (prefixRole (g := g) b)) (sw : Replay D W (keyRole (g := h) b)) :
    Sound I adv ρ (accepted p rot sw (prefixed b) (switching b)) :=
  HayateCertified.sound p rot sw _ _ I adv ρ
    (HayateExecution.protocol17 I adv ρ hq hQ qt qt' b p unique rot sw)

theorem one16
    (p : Plan D W (bill (HayateSingle.fused (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective p.encode)
    (rot : Replay D W (HayateSingle.fused (g := g)))
    (sw : Replay D W (HayateSingle.switching (g := h))) :
    Sound I adv ρ (accepted p rot sw single16 singleKey) :=
  HayateCertified.sound p rot sw _ _ I adv ρ
    (HayateExecution.one16 I adv ρ hq hQ qt qt' p unique rot sw)

theorem one17
    (p : Plan D W (bill (HayateSingle.prefixed (g := g))) (bill (HayateSingle.switching (g := h))))
    (unique : Function.Injective p.encode)
    (rot : Replay D W (HayateSingle.prefixed (g := g)))
    (sw : Replay D W (HayateSingle.switching (g := h))) :
    Sound I adv ρ (accepted p rot sw single17 singleKey) :=
  HayateCertified.sound p rot sw _ _ I adv ρ
    (HayateExecution.one17 I adv ρ hq hQ qt qt' p unique rot sw)

end
end FormalProof4FHE.HasteBoots.HayatePublic
