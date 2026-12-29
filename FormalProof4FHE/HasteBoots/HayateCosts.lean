module
public import FormalProof4FHE.HasteBoots.HayateChecks

@[expose] public section
/-!
# A nonuniform budget for long replays

Most transcript draws admit a much smaller event bound than the
coset queries. Keeping these two rates separate covers one scalar
per physical row and up to 2^32 tagged draws in total.
-/
namespace FormalProof4FHE.HasteBoots.HayateCosts

open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateFiatShamir HayateChecks HayateTape HayateReplay
open Quantum Finset
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

def light (bad : Event) := fraction bad ≤ 1 / (2:ℝ)^294

theorem field (bad : K → Prop) (count : (univ.filter bad).card ≤ 2^88) :
    light (draw bad) := by
  have up : fraction bad ≤ (2:ℝ)^88 / (2:ℝ)^383 := by
    simp only [fraction, rate]
    gcongr
    · exact_mod_cast count
    · exact_mod_cast HayateGoldSix.size.1.le
  refine (risk (by decide : 17 ≤ 576) bad).trans ((add_le_add le_rfl up).trans ?_)
  norm_num

variable {D X S : Type} {W : QReg → Type} {k : ℕ}
    (p : Plan D X S W k)

def budget : Prop :=
  k ≤ 2^32 ∧ ∃ wide : Finset (Fin k), wide.card ≤ 32 ∧
    ∀ i ∉ wide, ∀ x, light (p.decode i x).bad

def charge (wide : Finset (Fin k)) (i : Fin k) :=
  1 / (2:ℝ)^294 + if i ∈ wide then 1 / (2:ℝ)^267 else 0

theorem total (wide : Finset (Fin k)) :
    ∑ i, charge wide i =
      k * (1 / (2:ℝ)^294) + wide.card * (1 / (2:ℝ)^267) := by
  simp only [charge, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_le (size : k ≤ 2^32) (wide : Finset (Fin k)) (few : wide.card ≤ 32) :
    ∑ i, charge wide i ≤ 1 / (2:ℝ)^(130+131) := by
  rw [total]
  have a : (k : ℝ) ≤ 2^32 := by exact_mod_cast size
  have b : (wide.card : ℝ) ≤ 32 := by exact_mod_cast few
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right a (by positivity))
    (mul_le_mul_of_nonneg_right b (by positivity))) (by norm_num)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

theorem weighted {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (wide : Finset (Fin k)) (bits : ℕ)
    (small : ∀ i ∉ wide, ∀ x, light (p.decode i x).bad)
    (cap : ∑ i, charge wide i ≤ 1 / (2:ℝ)^(bits+131)) :
    success I adv ρ (fun f x => ¬ Safe (p.log f x)) ≤ ENNReal.ofReal (1 / (2:ℝ)^bits) := by
  refine (p.machine.hitsIn I ρ adv p.embed p.inj hq hQ p.init p.stable
    (fun i a => (p.decode i a).bad) (charge wide)
    (by intro i; unfold charge; split <;> positivity)
    (by intro i; unfold charge; split <;> norm_num) ?_ _ ?_).trans
    (scaled qt qt' bits cap)
  · intro i x
    unfold charge
    split
    · exact (p.decode i x).small.trans (le_add_of_nonneg_left (by positivity))
    · next h => rw [add_zero]; exact small i h x
  intro f x h
  by_contra! no
  apply h
  rintro raw bad ⟨i,hraw,hbad⟩
  rw [hraw,hbad]
  exact no i

theorem bounded {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fit : budget p) :
    success I adv ρ (fun f x => ¬ Safe (p.log f x)) ≤ ENNReal.ofReal (1 / (2:ℝ)^130) := by
  obtain ⟨size,wide,few,small⟩ := fit
  exact weighted p I adv ρ hq hQ qt qt' wide 130 small (sum_le size wide few)

theorem transfer {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fit : budget p)
    (win : (D → Tape) → (Σ B, W B) → Prop)
    (loss : ∀ f x, win f x → ¬ Safe (p.log f x)) :
    success I adv ρ win ≤ ENNReal.ofReal (1 / (2:ℝ)^130) :=
  (success_mono I adv ρ _ _ loss).trans (bounded p I adv ρ hq hQ qt qt' fit)

end
end FormalProof4FHE.HasteBoots.HayateCosts
