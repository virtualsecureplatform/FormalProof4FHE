module
public import FormalProof4FHE.HasteBoots.WhirMultiGame

@[expose] public section
/-! Reduce a whole adaptive interaction to one execution of the registered
verifier. There is no guessing of the winning submission index. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiBound
open InputIndexedOracle MeasureTheory
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirHonestWorkScale (estimate fits)
open WhirHonestWorkVerifier (log)
open WhirHonestWorkFocus (count relevant)
open WhirHonestWorkChecked (Counted joint forged)
open WhirMultiGame (Play Wins extract replay route)
open WhirHonestQueryRank (inputs exposedKeys)
open WhirSharedMachine (history)
open scoped Classical
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (s : Play)

def event (budget : ℕ → ℕ → ℕ → Prop) : Set World :=
  {w | ∃ q v n, Wins r parse w s q v n ∧ budget q v n}

theorem witness {w : World} {q v n : ℕ} (h : Wins r parse w s q v n) : Nonempty Request := by
  induction h with
  | query _ ih => exact ih
  | submit _ _ _ ih => exact ih
  | @win a _ _ _ => exact ⟨a⟩

theorem total (size : r.n ≤ 2^22) (W : ℕ) (pos : 1 ≤ W) :
    law (event r parse s (fun q v _ => q + v ≤ W)) ≤ (W : ENNReal) / 2^128 := by
  by_cases ex : Nonempty Request
  · obtain ⟨a⟩ := ex
    refine (measure_mono ?_).trans
      (WhirHonestWorkLow.work r parse (extract r parse s) (route a s) size W pos)
    rintro w ⟨q,v,n,hit,le⟩
    have h := replay r parse w a hit
    exact ⟨h.1.trans_le le,h.2⟩
  · have empty : event r parse s (fun q v _ => q + v ≤ W) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨q,v,n,hit,_⟩
      exact ex (witness r parse s hit)
    rw [empty,measure_empty]
    exact zero_le

theorem counted (w : World) (a : Request) (H T : ℕ) {q v n : ℕ}
    (h : Wins r parse w s q v n) (limit : q + n * 71 + 71 ≤ T) :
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
    refine (Finset.card_le_card (WhirHonestWorkEarly.subset ..)).trans
      ((WhirHonestWorkVerifier.add ..).trans ?_)
    exact (Nat.add_le_add (WhirMultiGame.trials r parse w h t)
      (WhirHonestWorkLimit.full w t r parse 9 _)).trans limit
  exact ⟨Or.inl (aux 106),Or.inl (aux 78),Or.inl (aux 47),Or.inl (aux 34)⟩

theorem ranked (size : r.n ≤ 2^22) (H T : ℕ) (hi : H + cap ≤ 2^128 + 2^120)
    (B : ℕ → ℕ → ℕ → Prop)
    (fitsBudget : ∀ q v n, 0 < n → v ≤ n * cap → B q v n → q + v ≤ H ∧ q + n * 71 + 71 ≤ T) :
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

end
end FormalProof4FHE.HasteBoots.WhirMultiBound
