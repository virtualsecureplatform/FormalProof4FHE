module
public import FormalProof4FHE.HasteBoots.WhirMultiReplay
public import FormalProof4FHE.HasteBoots.WhirMultiService

@[expose] public section
/-! Charge each command exactly once, with no separate submission tariff. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiRaw
open WhirMultiReplay (keys suffix)
open WhirMultiCompose (Valid Down)
open WhirMultiGame (replay Play Wins extract route label_value label_log)
open WhirHonestParentChecked (verify)
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestWorkChecked (Counted joint)
open WhirHonestWorkFocus (count)
open WhirHonestQueryRank (exposedKeys)
open WhirSharedMachine (history)
open WhirHonestWorkScale (estimate)
open WhirMultiBound (event witness)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirHonestParentChecked (accepted)
open WhirHonestStreamEightyPublic (correct)
open WhirMultiFeedback (check response)
open WhirHonestWorkVerifier (log append)
open WhirHonestQueryRank (inputs)
open WhirHonestWorkFocus (relevant)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (w : World)
    (fallback : Request) {s : Play} {q v n : ℕ}

variable (s : Play)
theorem counted (w : World) (a : Request) (H T : ℕ) {q v n : ℕ}
    (h : Wins r parse w s q v n) (limit : q + v ≤ T) :
    Counted r parse 9 (extract r parse s) (route a s) H T w := by
  intro fallback
  let p := extract r parse s
  have ok := (replay r parse w a h).2.1
  have aux (t : ℕ) :
      count (WhirRepresentative.step r.k) (joint r parse 9 p (route a s) H fallback) H t w ≤ T := by
    unfold count exposedKeys WhirRepresentative.step history
    rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
    change (inputs _ ((log _ w).take H)).card ≤ _
    rw [WhirHonestWorkVerifier.replay r parse 9 p (route a s) w ok fallback H]
    refine (Finset.card_le_card (WhirHonestWorkEarly.subset ..)).trans ?_
    have cost : (inputs (relevant t) (log (extract r parse s) w)).card ≤ q + v := by
      refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
        ((List.length_filterMap_le _ _).trans ?_))
      exact (replay r parse w a h).1.le
    obtain ⟨l,eq⟩ := suffix r parse w a h
    unfold p
    rw [eq,keys]
    rw [eq] at cost
    exact cost.trans limit
  exact ⟨Or.inl (aux 106),Or.inl (aux 78),Or.inl (aux 47),Or.inl (aux 34)⟩

theorem ranked (size : r.n ≤ 2^22) (H T : ℕ) (hi : H + cap ≤ 2^128 + 2^120)
    (B : ℕ → ℕ → ℕ → Prop)
    (fitsBudget : ∀ q v n, 0 < n → v ≤ n * cap → B q v n → q + v ≤ H ∧ q + v ≤ T) :
    law (event r parse s B) ≤ estimate (H + cap) T := by
  rcases Set.eq_empty_or_nonempty (event r parse s B) with empty|⟨w,q,v,n,h,_⟩
  · rw [empty,measure_empty];exact zero_le
  obtain ⟨a⟩ := witness r parse s h
  refine (measure_mono ?_).trans
    (WhirHonestWorkRange.ranked r parse 9 (extract r parse s) (route a s) size H T hi)
  rintro u ⟨i,j,k,hit,le⟩
  obtain ⟨pos,capV⟩ := WhirMultiGame.counts r parse u hit
  obtain ⟨bound,limit⟩ := fitsBudget i j k pos capV le
  have run := replay r parse u a hit
  exact ⟨⟨run.1.trans_le bound,run.2⟩,counted r parse s u a _ _ hit limit⟩

def commands (W q v _n : ℕ) := q + v ≤ W

theorem down (W : ℕ) : Down (commands W) :=
  fun _ _ _ _ le h => (Nat.add_le_add_right le _).trans h

theorem valid (W : ℕ) (lo : 2 ≤ W) (hi : W ≤ 2^128) : Valid W (commands W) := by
  intro prof read strat size
  refine (ranked prof read strat size W W (Nat.add_le_add hi (by decide))
    _ (fun _ _ _ _ _ le => ⟨le,le⟩)).trans ?_
  have unit : W - 1 + 1 = W := by omega
  by_cases small : W ≤ 2^120
  · apply WhirHonestWorkScale.fits
    have ww := Nat.mul_le_mul_left W small
    unfold cap
    linarith only [ww,lo,unit]
  · refine le_trans ?_ (WhirHonestWorkScale.large (W + cap) (W-1) (by unfold cap;omega))
    unfold estimate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right ..)) bot_le)

end
end FormalProof4FHE.HasteBoots.WhirMultiRaw
