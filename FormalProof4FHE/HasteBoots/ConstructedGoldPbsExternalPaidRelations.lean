module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCleanCosts
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAlgebraicTrace
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupTrace
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSwitchChecks
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
include profile single batch small

private theorem clean_estimate (coins : Measure Tape) (dummy : Digest) (event : {A : Type} → Program A → World → Prop) (rate : ENNReal)
    (estimate : RelationEstimate ctx key (decode initial) a dummy (@event) rate)
    (transfer : ∀ {A B : Type} (p : Program A) (q : Program B) w,
      (run p w).run.2 = (run q w).run.2 → event p w → event q w) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | FastHistory ctx key initial a e ∧ ¬extractionFailure ctx key (decode initial) a dummy e ∧
      ∃ n, event (prefixProgram ctx.bundle pre a e.1 n) e.2} ≤
      (rate*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let keep := fun e => FastHistory ctx key initial a e ∧ ¬extractionFailure ctx key (decode initial) a dummy e
  have paid := clean_program_risk_on ctx key initial a profile single batch small coins keep (@event) rate
    (fun _ h => h.1) (fun e n h => estimate.continued e n h.2) transfer estimate.bound
  simpa only [keep,and_assoc] using paid

private theorem clean_extraction_paid (coins : Measure Tape) (dummy : Digest) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | FastHistory ctx key initial a e ∧ extractionFailure ctx key (decode initial) a dummy e} ≤
      ((1/(2 : ENNReal)^158)*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  apply clean_program_risk_on ctx key initial a profile single batch small coins _ (extractionChecks ctx.bundle dummy) _
    (fun _ h => h) _ (fun _ _ _ eq h => trace_extraction eq _ _ h) (program_extraction_risk ctx.bundle dummy)
  exact fun e n _ h => extraction_continued ctx.bundle dummy _ _ e.2 h

private theorem clean_lookup_paid (coins : Measure Tape) (dummy : Digest) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | FastHistory ctx key initial a e ∧ lookupFailure ctx key (decode initial) a dummy e} ≤
      ((1/(2 : ENNReal)^167)*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let dec := decode initial
  let keep := fun e => FastHistory ctx key initial a e ∧
    ¬openingFailure ctx key dec a dummy e ∧ ¬extractionFailure ctx key dec a dummy e
  have safe (e) (n : ℕ) (h : keep e) : ¬GlobalReferenceBad.Bad (prefixProgram ctx.bundle pre a e.1 n) dummy e.2 := by
    rintro (root | other)
    · exact h.2.1 (Or.inl ⟨n,root⟩)
    · exact h.2.2 ⟨n,Or.inr (Or.inr (Or.inr other))⟩
  let test := fun {A : Type} (p : Program A) w => lookupChecks p dummy w ∧ ¬GlobalReferenceBad.Bad p dummy w
  apply (measure_mono (t := {e | keep e ∧ ∃ n, test (prefixProgram ctx.bundle pre a e.1 n) e.2}) ?_).trans
    (clean_program_risk_on ctx key initial a profile single batch small coins keep (@test) _ (fun _ h => h.1) ?_ ?_
      (fun p => program_lookup_risk p dummy))
  · rintro e ⟨fast,h,n,hit⟩
    exact ⟨⟨fast,h⟩,n,hit,safe e n ⟨fast,h⟩⟩
  · rintro e n good ⟨h,_⟩
    refine ⟨?_,safe e (n+1) good⟩
    rcases h with seed | sum | ident | eqn | degree
    · exact Or.inl (SeedOrderContinuation.bad _ _ _ seed)
    · exact Or.inr (Or.inl (CanonicalSumContinuation.lifetime_event _ dummy sum))
    · exact Or.inr (Or.inr (Or.inl (CanonicalCandidateContinuation.lifetime_event _ dummy ident)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (EqualityContinuation.lifetime_event _ dummy eqn))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (lookup_degree_continued _ _ _ dummy _ degree))))
  · intro A B p q w logs h
    exact ⟨trace_lookup logs dummy h.1,fun bad => h.2 (bad.imp (fun root => logs.symm ▸ root) (trace_other_agrees logs).mpr)⟩

/-- All algebraic failures in the first incorrect decision are priced on the
original caller's fast histories, after removing the primitive opening event. -/
theorem clean_relations_paid (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | FastHistory ctx key initial a e ∧ e ∉ primitiveOpening ctx key (decode initial) a dummy ∧
      ∃ n, badAt ctx.bundle pre a e n} ≤ (1/(2 : ENNReal)^129)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let dec := decode initial
  let mono := ConstructedGoldPbsMonomialWork.candidates ctx.bundle dummy
  let prod := ConstructedGoldPbsBlindProductWork.candidates ctx.bundle dummy
  let late : Fin 9 → Tape × World → Prop := ![
    switchFailure ctx key dec a dummy, radixFailure ctx key dec a dummy, accumulatorFailure ctx key dec a dummy,
    lookupFailure ctx key dec a dummy, blindTransformFailure ctx key dec a dummy, linkageFailure ctx key dec a dummy,
    productCheckFailure ctx key dec a mono dummy, productCheckFailure ctx key dec a prod dummy, blindLinearFailure ctx key dec a dummy]
  let kept := fun i => {e | FastHistory ctx key initial a e ∧ late i e}
  let extraction := {e | FastHistory ctx key initial a e ∧ extractionFailure ctx key dec a dummy e}
  have cover : {e | FastHistory ctx key initial a e ∧ e ∉ primitiveOpening ctx key dec a dummy ∧
      ∃ n, badAt ctx.bundle pre a e n} ⊆ extraction ∪ ⋃ i, kept i := by
    rintro e ⟨fast,noOpen,bad⟩
    rcases bad_opening_or_stage ctx key dec a dummy e primitive bad with op | stage
    · exact (noOpen (opening_failure_subset ctx key dec a dummy op)).elim
    rcases stage_extraction_or_relation ctx key dec a dummy e stage with ex | rel
    · exact Or.inl ⟨fast,ex⟩
    right
    rcases relation_switch_or_digits ctx key dec a dummy e primitive rel with sw | digits
    · exact Set.mem_iUnion.mpr ⟨0,fast,sw⟩
    rcases digit_radix_or_lookup ctx key dec a dummy e digits with rad | look
    · exact Set.mem_iUnion.mpr ⟨1,fast,rad⟩
    rcases blind_accumulator_cases ctx key dec a dummy e look with acc | rest
    · exact Set.mem_iUnion.mpr ⟨2,fast,acc⟩
    rcases switch_lookup_or_blind ctx key dec a dummy e rest with op | lookup | blind
    · exact (noOpen op).elim
    · exact Set.mem_iUnion.mpr ⟨3,fast,lookup⟩
    rcases blind_transform_cases ctx key dec a dummy e primitive blind with transform | left
    · exact Set.mem_iUnion.mpr ⟨4,fast,transform⟩
    rcases linkage_cases ctx key dec a dummy e left with link | rest
    · exact Set.mem_iUnion.mpr ⟨5,fast,link⟩
    rcases blind_product_cases ctx key dec a dummy e primitive rest with m | p | d
    · exact Set.mem_iUnion.mpr ⟨6,fast,m⟩
    · exact Set.mem_iUnion.mpr ⟨7,fast,p⟩
    · exact Set.mem_iUnion.mpr ⟨8,fast,blind_digit_covered ctx key dec a dummy e d⟩
  let W := expectedServiceWork ctx.bundle pre a μ
  have relax (j : ℕ) (le : 167 ≤ j) :
      ((1/(2 : ENNReal)^j)*2^28)*W ≤ ((1/2^167)*2^28)*W := by
    exact mul_le_mul' (mul_le_mul' (ENNReal.div_le_div_left (pow_le_pow_right' (by norm_num) le) _) le_rfl) le_rfl
  have bounds (i : Fin 9) : μ (kept i) ≤ ((1/(2 : ENNReal)^167)*2^28)*W := by
    fin_cases i
    · have est : RelationEstimate ctx key dec a dummy (switchChecks ctx.bundle dummy) (1/(2 : ENNReal)^234) := by
        constructor
        · intro e n clean h
          apply switch_continued _ _ _ _ _ _ h
          exact fun other => clean ⟨n+1,Or.inr (Or.inr (Or.inr other))⟩
        · exact program_switch_risk ctx.bundle dummy
      exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ est
        (fun _ _ _ eq h => trace_switch eq _ _ h)).trans (relax _ (by decide))
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (radix_estimate ctx key dec a dummy)
        (fun _ _ _ eq h => trace_radix eq _ _ _ h)).trans (relax _ (by decide))
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (accumulator_estimate ctx key dec a dummy)
        (fun _ _ _ eq ⟨pos,h⟩ => ⟨pos,trace_accumulator eq _ _ _ _ h⟩)).trans (relax _ (by decide))
    · exact clean_lookup_paid ctx key initial a profile single batch small coins dummy
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (blind_transform_estimate ctx key dec a dummy)
        (fun _ _ _ eq h => trace_blind_transform eq _ _ h)).trans (relax _ (by decide))
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (linkage_estimate ctx key dec a dummy)
        (fun _ _ _ eq h => trace_linkage eq _ _ _ h)).trans (relax _ (by decide))
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (product_check_estimate ctx key dec a dummy mono
        (NativeGoldMonomialCandidates.size ctx.bundle dummy)) (fun _ _ _ eq h => trace_blind_product eq _ h)).trans (relax _ (by decide))
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (product_check_estimate ctx key dec a dummy prod
        (NativeGoldRelationCandidates.keyed_size _)) (fun _ _ _ eq h => trace_blind_product eq _ h)).trans (relax _ (by decide))
    · exact (clean_estimate ctx key initial a profile single batch small coins dummy _ _ (blind_linear_estimate ctx key dec a dummy)
        (fun _ _ _ eq ⟨pos,h⟩ => ⟨pos,trace_blind_linear eq _ _ _ _ h⟩)).trans (relax _ (by decide))
  apply ((measure_mono cover).trans (measure_union_le extraction (⋃ i, kept i))).trans
  apply (add_le_add (clean_extraction_paid ctx key initial a profile single batch small coins dummy)
    ((measure_iUnion_le kept).trans (ENNReal.tsum_le_tsum bounds))).trans
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_mul,ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
