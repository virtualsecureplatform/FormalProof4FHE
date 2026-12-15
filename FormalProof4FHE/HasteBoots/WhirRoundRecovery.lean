module
public import FormalProof4FHE.HasteBoots.WhirRoundProximity

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundRecovery
open InputIndexedOracle MeasureTheory
open WhirRoundMachine (Policy)
open WhirRoundProximity (Replay recorded recovered geometry limit)
open WhirRoundFold (bits degreeLog queries)
open WhirRoundCertificate (eligible cost)
open WhirRoundBinding (checked data)
open WhirRoundGuarantee (Limits)
open WhirStoppedCache (frozenCache)
open WhirMerkleCache (cache)
open WhirRoundExposure (indices)
open scoped Classical
noncomputable section

abbrev TraceReaders := (i : Fin 4) → Replay i

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
  (p : Policy S A) (trace : TraceReaders) (t : Limits) (i : Fin 4)

def succeeds (w : World) := ∀ x, eligible step start q (p.out i) x w →
  let a := p.reader i x (frozenCache step start q x w)
  let final := cache step start q w
  let y := data a final
  recorded i y (trace i) step start q w →
  checked a final (indices (bits i) (t i) x w) → recovered i y

def cutoff := limit i + (2^degreeLog i - 1)

theorem cutoff_eq : cutoff i + 1 = WhirRoundProximity.minimum i := (geometry i).2.2

def rate : ENNReal := ((cutoff i : ENNReal) / 2^bits i)^t i

def risk :=
  (q : ENNReal) * (1 / 2^189) + ((q+1 : ℕ) : ENNReal) * (cost q + rate t i)

theorem one : law {w | ¬ succeeds step start q p trace t i w} ≤ risk q t i := by
  obtain ⟨exc,sz,ok⟩ := WhirRoundProximity.recover i (trace i) step start q
  have query := WhirRoundCertificate.boundAt step start q (p.out i) i
    (p.reader i) (limit i) (t i) (rate t i) le_rfl
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add sz query))
  intro w fail
  by_contra avoid
  apply fail
  intro x hx a final y draws auth
  have passed := (Classical.byContradiction (fun bad => avoid (.inr bad)) :
    WhirRoundCertificate.validAt step start q (p.out i) i (p.reader i) (limit i) (t i) w)
  apply ok w (fun bad => avoid (.inl bad)) y draws
  rw [← cutoff_eq]
  exact ((passed x hx).2 auth).2.1

def total (w : World) := ∀ i, succeeds step start q p trace t i w

theorem four : law {w | ¬ total step start q p trace t w} ≤ ∑ j, risk q t j := by
  let fail (j : Fin 4) := {w | ¬ succeeds step start q p trace t j w}
  refine (measure_mono (t := ⋃ j, fail j) ?_).trans
    ((measure_iUnion_fintype_le law fail).trans (Finset.sum_le_sum fun j _ =>
      one step start q p trace t j))
  exact fun _ h => Set.mem_iUnion.mpr (not_forall.mp h)

theorem monotone (hq : q ≤ 2^46) : risk q t i ≤ risk (2^46) t i := by
  have h : cost q ≤ cost (2^46) := by
    exact mul_le_mul' (Nat.cast_le.mpr hq) (ENNReal.div_le_div_right
      (Nat.cast_le.mpr (max_le_max hq le_rfl)) _)
  exact add_le_add (mul_le_mul' (Nat.cast_le.mpr hq) le_rfl)
    (mul_le_mul' (Nat.cast_le.mpr (Nat.succ_le_succ hq)) (add_le_add h le_rfl))

def raw : ℚ := ((cutoff i : ℚ) / 2^bits i)^t i

def price : ℚ := 2^46 * (1 / 2^189) + (2^46 + 1) *
  (2^46 * (2^46 / 2^512) + raw t i)

def budget : ℚ := price t 0 + price t 1 + price t 2 + price t 3

theorem finite : risk (2^46) t i ≠ ⊤ := by
  unfold risk cost rate
  finiteness

set_option exponentiation.threshold 600 in
theorem real_price : (risk (2^46) t i).toReal = (price t i : ℝ) := by
  unfold risk cost rate price raw
  rw [max_eq_left (by decide : 5 * 2^16 ≤ 2^46)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
  push_cast
  norm_num

theorem numeric (hq : q ≤ 2^46) (n : ℕ) (h : budget t ≤ 1 / 2^n) :
    law {w | ¬ total step start q p trace t w} ≤ 1 / 2^n := by
  refine (four step start q p trace t).trans ((Finset.sum_le_sum
    (fun j _ => monotone q t j hq)).trans ?_)
  have h0 := finite t 0
  have h1 := finite t 1
  have h2 := finite t 2
  have h3 := finite t 3
  rw [Fin.sum_univ_four]
  have r := (Rat.cast_le (K := ℝ)).mpr h
  unfold budget at r
  push_cast at r
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simpa (disch := finiteness) only [ENNReal.toReal_add,real_price,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_div,ENNReal.toReal_ofNat] using r

def tuned : Limits := ![164,110,69,51]

set_option maxHeartbeats 1000000 in
theorem estimates : budget queries ≤ 1 / 2^67 ∧ budget tuned ≤ 1 / 2^128 := by
  decide +kernel

theorem current (hq : q ≤ 2^46) :
    law {w | ¬ total step start q p trace queries w} ≤ 1 / 2^67 :=
  numeric step start q p trace queries hq _ estimates.1

theorem strengthened (hq : q ≤ 2^46) :
    law {w | ¬ total step start q p trace tuned w} ≤ 1 / 2^128 :=
  numeric step start q p trace tuned hq _ estimates.2

end
end FormalProof4FHE.HasteBoots.WhirRoundRecovery
