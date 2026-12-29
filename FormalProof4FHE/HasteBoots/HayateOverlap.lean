module
public import FormalProof4FHE.HasteBoots.HayatePrior
public import FormalProof4FHE.HasteBoots.HayateHalting

@[expose] public section
/-!
# Repeated child labels across verifier roles

The main role starts from the outer transcript. The second role may
also need an earlier read in the same domain. We restrict the second
loss event to paths with such a replay, reserving a separate charge for
coinciding child seeds. Only that role incurs the factor of four.
-/
namespace FormalProof4FHE.HasteBoots.HayateOverlap

open HayateProfiles (Tape)
open HayateAddress (Schedule Program Leaf)
open HayateOrder (Transcript)
open HayateCosts (charge total)
open HayateVerifier (wide wide_count)
open HayateChecks (Safe)
open HayateFiatShamir (success covered)
open HayateHalting (Fits Stream)
open HayateSecurity (Event)
open HayateReplay (split_success)
open HayateRole (Role calls)
open HayateCircuit (Reading Claim)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

variable {D A : Type} {W : QReg → Type} {bs : List Bool}

def ready (s : Schedule D W bs) : Event D W :=
  fun f l => ∀ i, HayatePrior.supported (s.domain i) (s.pick i) f l

theorem always (s : Schedule D W bs) (prior : s.causal) :
    ∀ f l, ready s f l := fun f l i => HayatePrior.direct _ _ (prior i) f l

def amp (q Q : ℕ) := ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2)

def amount (bs : List Bool) (q Q : ℕ) :=
  ENNReal.ofReal (∑ i, charge (wide bs) i) * amp q Q

def cap := ENNReal.ofReal (25/(2:ℝ)^139)

theorem margin {q Q : ℕ} (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fits : Fits bs) :
    ENNReal.ofReal (1/(2:ℝ)^169) + amount bs q Q ≤ cap := by
  have hx : Real.sqrt ((q : ℝ) * Q) ≤ (2:ℝ)^64 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (by exact_mod_cast qt) (by exact_mod_cast qt') (by positivity) (by positivity)
  have hh : (1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2 ≤ (1 + 2 * (2:ℝ)^64)^2 := by gcongr
  rw [amount,amp,total,wide_count]
  have a : (bs.length : ℝ) ≤ 2^18 := by exact_mod_cast fits.1
  have b : (bs.count true : ℝ) ≤ 6 := by exact_mod_cast fits.2
  have h := add_le_add (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 1/2^294))
    (mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 1/2^267))
  refine (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal h)
    (ENNReal.ofReal_le_ofReal hh))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)

include hq hQ

theorem shared (s : Schedule D W bs) (v : Program D A W bs) (allowed : Event D W) :
    success I adv ρ (fun f l => ready s f l ∧ allowed f l ∧ s.resolved v allowed f l ∧
      ¬ Safe (s.log v f l)) ≤ 4 * amount bs q Q := by
  let hit := fun i f l => ready s f l ∧ s.bad v allowed i f (s.pick i f l) (f (s.pick i f l))
  refine (covered I adv ρ _ hit ?_).trans ?_
  · rintro f l ⟨supp,ha,ok,fail⟩
    by_contra! h
    apply fail
    rintro y b ⟨i,rfl,rfl⟩
    rw [← s.current v allowed i f l ha ok]
    exact fun bad => h i ⟨supp,bad⟩
  rw [amount,ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ charge (wide bs) i by
    unfold charge; split <;> positivity),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact HayatePrior.find I adv ρ hq hQ _ (s.bad v allowed i) (s.pick i) (hit i)
    (fun f l h => ⟨s.inside i f l,h.1 i,h.2⟩) (s.stable v allowed i)
    (by unfold charge; split <;> positivity) (by unfold charge; split <;> norm_num)
    (s.local_rate v allowed i)

variable (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include qt qt'

theorem halted (t : Transcript D W bs) (size : bs.length ≤ 2^18) :
    success I adv ρ (fun f l => ready t.schedule f l ∧ HayateInterrupt.interrupted t f l) ≤
      4 * ENNReal.ofReal (1/(2:ℝ)^169) := by
  let hit := fun i f l => ready t.schedule f l ∧
    HayateInterrupt.bad t i f (t.query i f l) (f (t.query i f l))
  refine (covered I adv ρ _ hit ?_).trans
    (le_trans ?_ (mul_le_mul' le_rfl (HayateReplay.scaled qt qt' 169 (HayateInterrupt.total size))))
  · rintro f l ⟨ok,i,h⟩
    exact ⟨i,ok,h⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact HayatePrior.find I adv ρ hq hQ _ (HayateInterrupt.bad t i) (t.query i) (hit i)
    (fun f l h => ⟨t.schedule.inside i f l,h.1 i,h.2⟩) (HayateInterrupt.stable t i)
    (by positivity) (by norm_num) (fun _ _ => HayateStops.rate _)

variable {P X Y : Type} {k r d j n g : ℕ}
    {xs ys : List Bool} {goal : Claim k → Prop}
    {v : P → Role r d g j n bs X Y xs ys}
    (s : Stream D W v) (read : Reading v goal) (fits : Fits (calls j n d bs xs ys))

include fits

theorem first (prior : s.transcript.schedule.causal) :
    success I adv ρ (s.branch read).loss ≤ cap :=
  (split_success I adv ρ _ (HayateInterrupt.interrupted s.transcript) s.wrong
    (fun _ _ h => h)).trans ((add_le_add
      (HayateInterrupt.price s.transcript I adv ρ hq hQ qt qt' prior fits.1)
      (s.transcript.schedule.unscaled s.session.program s.allowed prior I adv ρ hq hQ)).trans
        (margin qt qt' fits))

theorem second :
    success I adv ρ (fun f l => ready s.transcript.schedule f l ∧ (s.branch read).loss f l) ≤
      4 * cap := by
  refine (split_success I adv ρ _ _ _ ?_).trans ((add_le_add
    (halted I adv ρ hq hQ qt qt' s.transcript fits.1)
    (shared I adv ρ hq hQ s.transcript.schedule s.session.program s.allowed)).trans ?_)
  · rintro f l ⟨ok,stop|loss⟩
    · exact Or.inl ⟨ok,stop⟩
    exact Or.inr ⟨ok,loss⟩
  rw [← mul_add]
  exact mul_le_mul' le_rfl (margin qt qt' fits)

end
end FormalProof4FHE.HasteBoots.HayateOverlap
