module
public import FormalProof4FHE.HasteBoots.HayateAddress
public import FormalProof4FHE.HasteBoots.HayateSingle
public import FormalProof4FHE.HasteBoots.HayateWired

@[expose] public section
/-!
# The registered proof with oracle-dependent decoding

This form of the bound supports a recovery procedure using other
oracle data, including intermediate commitments. Only the actual
FS address must be chosen without access to its own domain.
A submission can depend on every domain if the reached tests are
resolved. Hash binding, format coverage, and the actual correctness
error can be charged by HayateSecurity.transfer and HayateWired.total.
-/
namespace FormalProof4FHE.HasteBoots.HayateSession

open HayateRole (Role Result calls)
open HayateCircuit (Claim Reading)
open HayateNative
open HayateAddress (Schedule Program Leaf)
open HayateProfiles (Tape)
open HayateSecurity (Event Check Sound Priced pair coupled)
open HayateReplay (success_mono)
open HayateVerifier (Format)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {D P X Y : Type} {W : QReg → Type} {k r d j n g h : ℕ}
    {bs xs ys : List Bool} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys}

structure Session (D : Type) (W : QReg → Type) (v : P → Role r d g j n bs X Y xs ys) where
  schedule : Schedule D W (calls j n d bs xs ys)
  submit : (D → Tape) → Leaf W → P
  allowed : Event D W

namespace Session
variable (s : Session D W v)

def program : Program D (Result X Y j n) W (calls j n d bs xs ys) :=
  fun f l => (v (s.submit f l)).play

def opened (f : D → Tape) (l : Leaf W) := s.schedule.output s.program f l

def resolved := s.schedule.resolved s.program s.allowed

def checked (read : Reading v goal) : Check D W k := fun f l c =>
  let p := s.submit f l
  let a := s.opened f l
  s.allowed f l ∧ s.resolved f l ∧ (v p).accepts a ∧ (v p).linked a ∧ read.registered p a.x c

end Session

def batch16 (b : Batch) (m : Session D W (fusedRole (g := g) b))
    (a : Session D W (keyRole (g := h) b)) :=
  pair (m.checked (HayateCircuit.fused b)) (a.checked (HayateCircuit.switching b))

def batch17 (b : Batch) (m : Session D W (prefixRole (g := g) b))
    (a : Session D W (keyRole (g := h) b)) :=
  pair (m.checked (HayateCircuit.prefixLayout b)) (a.checked (HayateCircuit.switching b))

def single16 (m : Session D W (HayateSingle.fused (g := g)))
    (a : Session D W (HayateSingle.switching (g := h))) :=
  pair (m.checked HayateSingle.main16) (a.checked HayateSingle.key)

def single17 (m : Session D W (HayateSingle.prefixed (g := g)))
    (a : Session D W (HayateSingle.switching (g := h))) :=
  pair (m.checked HayateSingle.main17) (a.checked HayateSingle.key)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)

include hq hQ qt qt'

theorem price (a : Session D W v) (read : Reading v goal)
    (prior : a.schedule.causal) (cost : Format.Cost (calls j n d bs xs ys) 133) : Priced I adv ρ (a.checked read) goal := by
  intro c
  refine (success_mono I adv ρ _ _ ?_).trans
    (a.schedule.priced a.program a.allowed prior I adv ρ hq hQ qt qt' cost)
  rintro f l ⟨⟨allowed,ok,pass,link,reg⟩,bad⟩
  exact ⟨allowed,ok,fun safe => bad (read.recover _ _ _ reg
    ((v (a.submit f l)).recover _ safe (a.schedule.recorded a.program f l) link pass))⟩

theorem protocol16 (b : Batch) (m : Session D W (fusedRole (g := g) b))
    (a : Session D W (keyRole (g := h) b))
    (first : m.schedule.causal) (second : a.schedule.causal) : Sound I adv ρ (batch16 b m a) :=
  coupled I adv ρ (price I adv ρ hq hQ qt qt' m (HayateCircuit.fused b) first (budget b).1)
    (price I adv ρ hq hQ qt qt' a (HayateCircuit.switching b) second (budget b).2.2)

theorem protocol17 (b : Batch) (m : Session D W (prefixRole (g := g) b))
    (a : Session D W (keyRole (g := h) b))
    (first : m.schedule.causal) (second : a.schedule.causal) : Sound I adv ρ (batch17 b m a) :=
  coupled I adv ρ (price I adv ρ hq hQ qt qt' m (HayateCircuit.prefixLayout b) first (budget b).2.1)
    (price I adv ρ hq hQ qt qt' a (HayateCircuit.switching b) second (budget b).2.2)

theorem one16 (m : Session D W (HayateSingle.fused (g := g)))
    (a : Session D W (HayateSingle.switching (g := h)))
    (first : m.schedule.causal) (second : a.schedule.causal) : Sound I adv ρ (single16 m a) :=
  coupled I adv ρ (price I adv ρ hq hQ qt qt' m HayateSingle.main16 first HayateSingle.price.1)
    (price I adv ρ hq hQ qt qt' a HayateSingle.key second HayateSingle.price.2.2)

theorem one17 (m : Session D W (HayateSingle.prefixed (g := g)))
    (a : Session D W (HayateSingle.switching (g := h)))
    (first : m.schedule.causal) (second : a.schedule.causal) : Sound I adv ρ (single17 m a) :=
  coupled I adv ρ (price I adv ρ hq hQ qt qt' m HayateSingle.main17 first HayateSingle.price.2.1)
    (price I adv ρ hq hQ qt qt' a HayateSingle.key second HayateSingle.price.2.2)

end
end FormalProof4FHE.HasteBoots.HayateSession
