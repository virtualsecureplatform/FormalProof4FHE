module
public import FormalProof4FHE.HasteBoots.WhirMultiBound

@[expose] public section
/-! One adaptive execution with a common oracle and a reusable public verifier.
The three counters record adversary commands, verifier commands and submissions
through the first accepted incorrect claim. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiReplay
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

theorem suffix (h : Wins r parse w s q v n) :
    ∃ l, log (extract r parse s) w = l ++
      log (verify r parse 9 (route fallback s (value (extract r parse s) w))) w := by
  induction h with
  | query tail ih =>
    obtain ⟨l,eq⟩ := ih
    simp only [extract,append,result,label_log,label_value,route,eq]
    exact ⟨_ ++ l,(List.append_assoc ..).symm⟩
  | @submit a f q v n b ans safe tail ih =>
    obtain ⟨l,old⟩ := ih
    have eq : value (check r parse a) w = b :=
      Bool.eq_iff_iff.mpr ((response r parse a w).trans ans.symm)
    have no : ¬ (b = true ∧ ¬ correct a.table) := fun h => h.2 (safe h.1)
    simp only [extract,append,result,eq,ite_eq_right no,label_log,label_value,route,old]
    exact ⟨_ ++ l,(List.append_assoc ..).symm⟩
  | @win a f ok bad =>
    have yes := (response r parse a w).mpr ok
    obtain ⟨z,hz⟩ := ok
    rw [WhirPrefixCongruence.done] at hz
    simp only [extract,append,result,yes,true_and,ite_eq_left bad]
    refine ⟨[],?_⟩
    change log (check r parse a) w ++ [] = [] ++ log (verify r parse 9 a) w
    rw [WhirMultiFeedback.transcript,List.take_of_length_le (show (log (verify r parse 9 a) w).length ≤ cap from hz.1),List.append_nil,List.nil_append]

theorem keys (t : ℕ) (l m : List Observation) :
    inputs (relevant t) (l ++ m ++ m) = inputs (relevant t) (l ++ m) := by
  simp only [inputs,WhirMerkleCache.keys,List.filterMap_append,List.toFinset_append,
    Finset.union_assoc,Finset.union_idempotent]

variable (s : Play)

theorem counted (w : World) (a : Request) (H T : ℕ) {q v n : ℕ}
    (h : Wins r parse w s q v n) (limit : q + n * 71 ≤ T) :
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
    have cost := WhirMultiGame.trials r parse w h t
    obtain ⟨l,eq⟩ := suffix r parse w a h
    unfold p
    rw [eq,keys]
    rw [eq] at cost
    exact cost.trans limit
  exact ⟨Or.inl (aux 106),Or.inl (aux 78),Or.inl (aux 47),Or.inl (aux 34)⟩

theorem ranked (size : r.n ≤ 2^22) (H T : ℕ) (hi : H + cap ≤ 2^128 + 2^120)
    (B : ℕ → ℕ → ℕ → Prop)
    (fitsBudget : ∀ q v n, 0 < n → v ≤ n * cap → B q v n → q + v ≤ H ∧ q + n * 71 ≤ T) :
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
end FormalProof4FHE.HasteBoots.WhirMultiReplay
