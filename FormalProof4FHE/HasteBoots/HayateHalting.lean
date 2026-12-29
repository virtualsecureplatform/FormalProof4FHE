module
public import FormalProof4FHE.HasteBoots.HayateTable

@[expose] public section
/-!
# One bound including early halts in either role

We pessimistically count a first exceptional sampler response as a win
even if no opening or second role can be decoded. On a completed
transcript use the registered checks. The same adversary, random oracle
and state occur throughout. No independence between the checks is needed.
-/
namespace FormalProof4FHE.HasteBoots.HayateHalting

open HayateRole (Role calls)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateCircuit (Claim Reading)
open HayateSession (Session)
open HayateProfiles (Tape)
open HayateSecurity (Event Check Sound pair)
open HayateNative
open HayateSchedule (fused prefixed switching)
open HayateVerifier (wide wide_count)
open HayateCosts (charge total)
open HayateFiatShamir (success)
open HayateReplay (split_success amplification)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

def Fits (bs : List Bool) := bs.length ≤ 2^18 ∧ bs.count true ≤ 6

theorem batch (b : Batch) : Fits (fused b.gates b.bits b.rows16) ∧
    Fits (prefixed b.bits b.rows17) ∧ Fits (switching b.gates b.bits) := by
  obtain ⟨bits,a,c⟩ := b.limits
  have sz : b.gates ≤ 1024 := b.size
  obtain ⟨f,_,k,u,_,w⟩ := HayateSchedule.counts b.gates b.bits b.rows16
  have p := HayateSchedule.counts b.gates b.bits b.rows17
  have m : HayateSchedule.mainGkr b.bits ≤ 562 := HayateGkr.small (by decide) (by omega)
  have l : HayateSchedule.keyGkr b.bits ≤ 562 := HayateGkr.small (by decide) (by omega)
  exact ⟨⟨by omega,u.le⟩,⟨by omega,p.2.2.2.2.1.le⟩,⟨by omega,w.le⟩⟩

theorem single : Fits HayateSingle.f16 ∧ Fits HayateSingle.f17 ∧ Fits HayateSingle.ks := by
  obtain ⟨a,b,c,d,e⟩ := HayateSingle.counts
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem budget {bs : List Bool} (cap : Fits bs) {q Q : ℕ} (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) :
    ENNReal.ofReal (1/(2:ℝ)^169) +
      ENNReal.ofReal (∑ i, charge (wide bs) i) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) ≤
    ENNReal.ofReal (1/(2:ℝ)^133) := by
  rw [total,wide_count]
  have a : (bs.length : ℝ) ≤ 2^18 := by exact_mod_cast cap.1
  have b : (bs.count true : ℝ) ≤ 6 := by exact_mod_cast cap.2
  have h := add_le_add (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 1/2^294))
    (mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 1/2^267))
  refine (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal h)
    (ENNReal.ofReal_le_ofReal (amplification qt qt')))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable {D P X Y : Type} {W : QReg → Type} {k r d j n g h : ℕ}
    {bs xs ys : List Bool} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys}

structure Stream (D : Type) (W : QReg → Type) (v : P → Role r d g j n bs X Y xs ys) where
  transcript : Transcript D W (calls j n d bs xs ys)
  submit : (D → Tape) → Leaf W → P
  allowed : Event D W

structure Branch (D : Type) (W : QReg → Type) (goal : Claim k → Prop) where
  stop : Event D W
  check : Check D W k
  loss : Event D W
  halt : ∀ f l, stop f l → loss f l
  safe : ∀ f l c, check f l c → ¬ loss f l → goal c

namespace Stream
variable (s : Stream D W v)

def session : Session D W v := ⟨s.transcript.schedule,s.submit,s.allowed⟩

def wrong : Event D W := fun f l => s.allowed f l ∧ s.session.resolved f l ∧
  ¬ HayateChecks.Safe (s.transcript.schedule.log s.session.program f l)

def branch (read : Reading v goal) : Branch D W goal where
  stop := HayateInterrupt.interrupted s.transcript
  check := s.session.checked read
  loss := fun f l => HayateInterrupt.interrupted s.transcript f l ∨ s.wrong f l
  halt := fun _ _ h => Or.inl h
  safe := by
    rintro f l c ⟨ok,res,pass,link,reg⟩ clean
    have safe : HayateChecks.Safe (s.transcript.schedule.log s.session.program f l) := by
      by_contra h
      exact clean (Or.inr ⟨ok,res,h⟩)
    exact read.recover _ _ _ reg ((v (s.submit f l)).recover _ safe
      (s.transcript.schedule.recorded s.session.program f l) link pass)
end Stream

def both (a : Branch D W (@Claim.main k)) (b : Branch D W (@Claim.key k)) : Check D W k :=
  fun f l c => a.stop f l ∨ b.stop f l ∨ pair a.check b.check f l c

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

theorem combine (a : Branch D W (@Claim.main k)) (b : Branch D W (@Claim.key k))
    (main : success I adv ρ a.loss ≤ ENNReal.ofReal (1/(2:ℝ)^133))
    (key : success I adv ρ b.loss ≤ ENNReal.ofReal (1/(2:ℝ)^133)) :
    Sound I adv ρ (both a b) := by
  intro c
  refine (split_success I adv ρ _ a.loss b.loss ?_).trans ((add_le_add main key).trans ?_)
  · rintro f l ⟨halt|halt|⟨left,right⟩,bad⟩
    · exact Or.inl (a.halt f l halt)
    · exact Or.inr (b.halt f l halt)
    by_contra! ok
    exact HayateSecurity.no_failure (c f l) (a.safe f l _ left ok.1)
      (b.safe f l _ right ok.2) bad
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include hq hQ qt qt'

theorem price (s : Stream D W v) (read : Reading v goal)
    (prior : s.transcript.schedule.causal) (cap : Fits (calls j n d bs xs ys)) :
    success I adv ρ (s.branch read).loss ≤ ENNReal.ofReal (1/(2:ℝ)^133) :=
  (split_success I adv ρ _ (HayateInterrupt.interrupted s.transcript) s.wrong
    (fun _ _ h => h)).trans ((add_le_add
      (HayateInterrupt.price s.transcript I adv ρ hq hQ qt qt' prior cap.1)
      (s.transcript.schedule.unscaled s.session.program s.allowed prior I adv ρ hq hQ)).trans
        (budget cap qt qt'))

theorem protocol16 (b : Batch) (m : Stream D W (fusedRole (g := g) b))
    (a : Stream D W (keyRole (g := h) b))
    (first : m.transcript.schedule.causal) (second : a.transcript.schedule.causal) :
    Sound I adv ρ (both (m.branch (HayateCircuit.fused b)) (a.branch (HayateCircuit.switching b))) :=
  combine I adv ρ _ _ (price I adv ρ hq hQ qt qt' m (HayateCircuit.fused b) first (batch b).1)
    (price I adv ρ hq hQ qt qt' a (HayateCircuit.switching b) second (batch b).2.2)

theorem protocol17 (b : Batch) (m : Stream D W (prefixRole (g := g) b))
    (a : Stream D W (keyRole (g := h) b))
    (first : m.transcript.schedule.causal) (second : a.transcript.schedule.causal) :
    Sound I adv ρ (both (m.branch (HayateCircuit.prefixLayout b))
      (a.branch (HayateCircuit.switching b))) :=
  combine I adv ρ _ _ (price I adv ρ hq hQ qt qt' m (HayateCircuit.prefixLayout b) first (batch b).2.1)
    (price I adv ρ hq hQ qt qt' a (HayateCircuit.switching b) second (batch b).2.2)

theorem one16 (m : Stream D W (HayateSingle.fused (g := g)))
    (a : Stream D W (HayateSingle.switching (g := h)))
    (first : m.transcript.schedule.causal) (second : a.transcript.schedule.causal) :
    Sound I adv ρ (both (m.branch HayateSingle.main16) (a.branch HayateSingle.key)) :=
  combine I adv ρ _ _ (price I adv ρ hq hQ qt qt' m HayateSingle.main16 first single.1)
    (price I adv ρ hq hQ qt qt' a HayateSingle.key second single.2.2)

theorem one17 (m : Stream D W (HayateSingle.prefixed (g := g)))
    (a : Stream D W (HayateSingle.switching (g := h)))
    (first : m.transcript.schedule.causal) (second : a.transcript.schedule.causal) :
    Sound I adv ρ (both (m.branch HayateSingle.main17) (a.branch HayateSingle.key)) :=
  combine I adv ρ _ _ (price I adv ρ hq hQ qt qt' m HayateSingle.main17 first single.2.1)
    (price I adv ρ hq hQ qt qt' a HayateSingle.key second single.2.2)

end
end FormalProof4FHE.HasteBoots.HayateHalting
