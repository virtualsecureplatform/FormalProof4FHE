module
public import FormalProof4FHE.HasteBoots.HayateProfiles

@[expose] public section
/-!
# Local checks on a shared byte-oracle replay

The verifier obtains each response from the actual table. The local
event must be fixed by the tagged input. A replay can start after any
disjoint phases. All the field and index requests below use the same
fixed output alphabet, with unused bytes ignored.
-/
namespace FormalProof4FHE.HasteBoots.HayateChecks

open Quantum HayateFiatShamir HayateReplay HayateTape
open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayateQuantumFold (firstBytes scalar)
open WhirNoPowQueries
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

abbrev Event := Tape → Prop

/-- The predicate records which local checks are bound at replayed
    inputs. It can be shared by multiple parts of a verifier. -/
abbrev Log := Tape → Event → Prop

def Safe (log : Log) : Prop := ∀ raw bad, log raw bad → ¬ bad raw

def draw (bad : K → Prop) (raw : Tape) : Prop :=
  (HayateTape.sextic raw).elim True bad

theorem Safe.scalar {log : Log} (safe : Safe log) {raw : Tape} {bad : K → Prop}
    (atInput : log raw (draw bad)) : ¬ bad (scalar raw) := by
  have h := safe _ _ atInput
  unfold draw at h
  unfold HayateQuantumFold.scalar
  cases he : HayateTape.sextic raw <;> simp_all

structure Test where
  bad : Event
  small : fraction bad ≤ 1 / (2:ℝ)^267

def Test.field (bad : K → Prop) (count : (Finset.univ.filter bad).card ≤ 2^115) : Test where
  bad := draw bad
  small := by
    have up : fraction bad ≤ (2:ℝ)^115 / (2:ℝ)^383 := by
      simp only [fraction, rate]
      gcongr
      · exact_mod_cast count
      · exact_mod_cast HayateGoldSix.size.1.le
    refine (risk (by decide : 17 ≤ 576) bad).trans ((add_le_add le_rfl up).trans ?_)
    norm_num

def Test.query {t b : ℕ} (fits : b ≤ 64) (h : t ≤ 576)
    {agr : ℚ} (ha : 0 ≤ agr) (cap : agr^t ≤ (1:ℚ) / ((2^268 : ℕ) : ℚ))
    (good : Finset (Fin (2^b))) : Test where
  bad := fun raw => HayateQuery.bad agr good (firstBytes h raw)
  small := by
    rw [HayateQuantumFold.prefix_law]
    refine (HayateQuery.rate_le ha fits good).trans
      (((Rat.cast_le (K := ℝ)).mpr cap).trans ?_)
    norm_num

def Test.skip : Test where
  bad := fun _ => False
  small := by simp only [fraction, rate, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

variable {D X S : Type} {W : QReg → Type} {k : ℕ}

structure Plan (D X S : Type) (W : QReg → Type) (k : ℕ) where
  machine : Machine X Tape S k
  embed : Fin k × X → D
  inj : Function.Injective embed
  init : (D → Tape) → (Σ B, W B) → S
  stable : ∀ f g, (∀ z, z ∉ Set.range embed → f z = g z) → init f = init g
  decode : Fin k → X → Test

namespace Plan
variable (p : Plan D X S W k)

def atRound (f : D → Tape) (leaf : Σ B, W B) (i : Fin k) : X :=
  p.machine.input i (p.machine.run (f ∘ p.embed) (p.init f leaf) i.val)

def log (f : D → Tape) (leaf : Σ B, W B) : Log :=
  fun raw bad => ∃ i, let x := p.atRound f leaf i
                     raw = f (p.embed (i,x)) ∧ bad = (p.decode i x).bad

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

theorem bounded {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (len : k ≤ 64) :
    success I adv ρ (fun f x => ¬ Safe (p.log f x)) ≤ ENNReal.ofReal (1 / (2:ℝ)^130) := by
  refine (p.machine.hitsIn I ρ adv p.embed p.inj hq hQ p.init p.stable
    (fun i a => (p.decode i a).bad) (fun _ => 1 / (2:ℝ)^267)
    (by intros; positivity) (by intros; norm_num) (fun i a => (p.decode i a).small)
    _ ?_).trans (scaled qt qt' 130 ?_)
  · intro f x h
    by_contra! no
    apply h
    rintro raw bad ⟨i,hraw,hbad⟩
    rw [hraw,hbad]
    exact no i
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) (by positivity))
      (by norm_num)

theorem transfer {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (len : k ≤ 64)
    (win : (D → Tape) → (Σ B, W B) → Prop)
    (loss : ∀ f x, win f x → ¬ Safe (p.log f x)) :
    success I adv ρ win ≤ ENNReal.ofReal (1 / (2:ℝ)^130) :=
  (success_mono I adv ρ _ _ loss).trans (p.bounded I adv ρ hq hQ qt qt' len)

end Plan

end
end FormalProof4FHE.HasteBoots.HayateChecks
