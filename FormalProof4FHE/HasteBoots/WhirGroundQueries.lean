module
public import FormalProof4FHE.HasteBoots.WhirPowRetries
public import FormalProof4FHE.HasteBoots.WhirSharedShake
import all Init.Data.String.Defs

@[expose] public section
/-! Sample the WHIR seed, search for a passing nonce on the same
oracle and draw coset positions after appending that nonce. -/
namespace FormalProof4FHE.HasteBoots.WhirGroundQueries
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace seen record chosen fixed)
open WhirLifetimeSearch (path on_path)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open WhirJointQueries (Seed Nonce seedPhase powInput queryInput positions afterNonce)
open WhirPowRetries (cycle pending)
open WhirMachinePrefixes (powPass)
open WhirMerkleCache (keys keyOf)
open scoped Classical
noncomputable section

def answer {A : Type} (p : Program A) (w : World) := (run p (shared w)).run.1

/-- The event of retaining the prefix can depend on the entire returned
value. Only the continuation's event needs to be invariant under replay. -/
theorem follow {A : Type} (p : Program A) (keep : A → Prop) (next : A → Set World)
    (r : ENNReal)
    (localLaw : ∀ w, keep (answer p w) →
      let e := next (answer p w)
      MeasurableSet e ∧ law (OraclePosterior.override (seen (path p w)) w ⁻¹' e) = r) :
    law {w | keep (answer p w) ∧ w ∈ next (answer p w)} =
      law {w | keep (answer p w)} * r := by
  rw [WhirAdaptiveSearch.partition p,WhirAdaptiveSearch.partition p {w | keep (answer p w)},
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have eq (w) (hw : w ∈ cell l) : answer p w = chosen p l := fixed p l hl w hw
  by_cases k : keep (chosen p l)
  · have both : cell l ∩ {w | keep (answer p w) ∧ w ∈ next (answer p w)} =
        cell l ∩ next (chosen p l) := by
      ext w
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
      exact and_congr_right fun hw => by rw [eq w hw,and_iff_right k]
    have one : cell l ∩ {w | keep (answer p w)} = cell l :=
      Set.inter_eq_self_of_subset_left fun w hw => show keep (answer p w) by rw [eq w hw]; exact k
    have same : path p (tape l) = l := (on_path p l hl _).mp (fun _ _ => rfl)
    have law' := localLaw (tape l) k
    dsimp only at law'
    rw [same,show answer p (tape l) = chosen p l from rfl] at law'
    rw [both,one,cell,OraclePosterior.assignment_event _ _ _ law'.1]
    exact congrArg (fun z => law (cell l) * z) law'.2
  · have empty : cell l ∩ {w | keep (answer p w)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w h => k ((eq w h.1) ▸ h.2)
    have empty' : cell l ∩ {w | keep (answer p w) ∧ w ∈ next (answer p w)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w h => k ((eq w h.1) ▸ h.2.1)
    rw [empty,empty',measure_empty,zero_mul]

def nonce (i : ℕ) : Nonce := ⟨i % 2^64,Nat.mod_lt _ (by positivity)⟩

variable (b : ℕ) (s : Seed)

def find : ℕ → ℕ → Program (Option Nonce)
  | 0, _ => .pure none
  | q+1, i => .hash (cycle s i) fun d =>
      if powPass (2^(24-b)) d then .pure (some (nonce i)) else find q (i+1)

theorem found (q i : ℕ) (w : World) :
    (answer (find b s q i) w = none ↔
      ∀ j < q, ¬powPass (2^(24-b)) (sha512 (shared w) (cycle s (i+j)))) ∧
    (∀ n, answer (find b s q i) w = some n →
      n.val < i+q ∧ powPass (2^(24-b)) (sha512 (shared w) (powInput s n))) ∧
    ∀ x ∈ keys (path (find b s q i) w), ∃ j, x = cycle s j := by
  induction q generalizing i with
  | zero =>
    change (none = (none : Option Nonce) ↔ _) ∧
      (∀ n, none = (some n : Option Nonce) → _) ∧ ∀ x ∈ keys [], _
    simp [keys]
  | succ q ih =>
    let d := sha512 (shared w) (cycle s i)
    let cont : Program (Option Nonce) :=
      if powPass (2^(24-b)) d then .pure (some (nonce i)) else find b s q (i+1)
    have paths : keys (path (find b s (q+1) i) w) = cycle s i :: keys (path cont w) := by
      change keys (.hash (cycle s i) (List.ofFn d) :: path cont w) = _
      simp [keys,keyOf]
    have rep : answer (find b s (q+1) i) w = answer cont w := rfl
    rw [rep,paths]
    unfold cont
    split
    next pass =>
      have hit : powPass (2^(24-b)) (sha512 (shared w) (powInput s (nonce i))) := pass
      refine ⟨⟨fun h => (nomatch (show some (nonce i) = none from h)),
        fun h => (h 0 (Nat.zero_lt_succ _) pass).elim⟩,?_,?_⟩
      · intro n h
        have e : nonce i = n := Option.some.inj h
        subst n
        exact ⟨(Nat.mod_le _ _).trans_lt (by omega),hit⟩
      · change ∀ x ∈ cycle s i :: keys [], _
        simp [keys]
    next miss =>
      refine ⟨(ih (i+1)).1.trans ?_,?_,?_⟩
      · constructor
        · intro h j hj
          cases j with
          | zero => exact miss
          | succ j =>
            rw [show i+j.succ = i+1+j by omega]
            exact h j (by omega)
        · intro h j hj
          rw [show i+1+j = i+(j+1) by omega]
          exact h _ (by omega)
      · intro n hn
        rw [show i+(q+1) = i+1+q by omega]
        exact (ih (i+1)).2.1 n hn
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | m
        · exact ⟨i,rfl⟩
        exact (ih (i+1)).2.2 x m

variable (tr : Transcript)

def seedProgram := NativeTranscriptProgram.challengeBytes tr (utf8 "WHIR PoW seed v1") 32

def mine (q : ℕ) : Program (Seed × Option Nonce) :=
  OracleProgram.bind (seedProgram tr) fun a =>
    OracleProgram.bind (find b a q 0) fun n => .pure (a,n)

theorem seeded (w : World) : answer (seedProgram tr) w = (seedPhase tr w).run.1 := rfl

theorem seed_keys (w : World) :
    keys (path (seedProgram tr) w) = [requestInput tr (utf8 "WHIR PoW seed v1") 32] := by
  change keys (challengeBytes (shared w) tr _ 32).run.2 = _
  rw [challenge_observations]
  simp [keys,List.filterMap_cons,keyOf,bytes_length]

theorem answer_eq (q : ℕ) (w : World) :
    answer (mine b tr q) w =
      ((seedPhase tr w).run.1,answer (find b (seedPhase tr w).run.1 q 0) w) := by
  unfold mine answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  rfl

theorem trace_eq (q : ℕ) (w : World) :
    path (mine b tr q) w =
      path (seedProgram tr) w ++ path (find b (seedPhase tr w).run.1 q 0) w := by
  unfold mine path
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,
    ObservationReplay.run_bind]
  change path (seedProgram tr) w ++ (path (find b (seedPhase tr w).run.1 q 0) w ++ []) = _
  rw [List.append_nil]
  rfl

theorem valid (q : ℕ) (w : World) (n : Nonce)
    (ok : (answer (mine b tr q) w).2 = some n) :
    n.val < q ∧ powPass (2^(24-b)) (sha512 (shared w) (powInput (seedPhase tr w).run.1 n)) := by
  rw [answer_eq] at ok
  simpa only [Nat.zero_add] using (found b (seedPhase tr w).run.1 q 0 w).2.1 n ok

theorem failed (q : ℕ) (w : World) :
    (answer (mine b tr q) w).2 = none ↔ w ∈ pending b (cycle (seedPhase tr w).run.1) q := by
  rw [answer_eq]
  simp only [pending,Set.mem_ofPred_eq]
  rw [(found _ _ _ _ _).1,(WhirPowRetries.result b _ q 0 w).1]
  simp [WhirAdaptiveInputs.pow_hit]

theorem unused (q t : ℕ) (w : World) (n : Nonce) :
    queryInput (answer (mine b tr q) w).1 n t ∉ keys (path (mine b tr q) w) := by
  rw [answer_eq,trace_eq]
  intro h
  rw [keys,List.filterMap_append,List.mem_append] at h
  rcases h with old | new
  · rw [← keys,seed_keys,List.mem_singleton] at old
    have len := congrArg List.length old
    dsimp only at len
    unfold queryInput afterNonce requestInput appendBytes seedPhase absorb at len
    simp only [challenge_state,requestInput,absorb,List.length_append,
      TranscriptFrame.encode_length] at len
    omega
  · obtain ⟨i,eq⟩ := (found b (seedPhase tr w).run.1 q 0 w).2.2 _ new
    have len : (seedPhase tr w).run.1.1.length = 32 := challenge_length _ _ _ _
    have lt := WhirSharedShake.long (seedPhase tr w).run.1 n t
    change queryInput (seedPhase tr w).run.1 n t =
      powInput (seedPhase tr w).run.1 (nonce i) at eq
    rw [eq,WhirSharedShake.short _ len] at lt
    exact lt.false

theorem complete (grind : b = 17 ∨ b = 18) :
    ∃ bad : Set World, law bad ≤ 1 / 2^128 ∧ ∀ w ∉ bad, ∀ state : Transcript,
      ∃ n, (answer (mine b state (2^b * 384)) w).2 = some n ∧
        n.val < 2^b * 384 ∧ powPass (2^(24-b))
          (sha512 (shared w) (powInput (seedPhase state w).run.1 n)) := by
  refine ⟨_,WhirPowRetries.adaptive b grind,?_⟩
  intro w h state
  cases e : (answer (mine b state (2^b * 384)) w).2 with
  | some n => exact ⟨n,rfl,valid b state _ w n e⟩
  | none =>
    exact (h ⟨(seedPhase state w).run.1,challenge_length _ _ _ _,
      (failed b state _ w).mp e⟩).elim

theorem seed_separate (len : s.1.length = 32) (n : Nonce) :
    powInput s n ≠ requestInput tr (utf8 "WHIR PoW seed v1") 32 := by
  intro eq
  have size := congrArg List.length eq
  rw [WhirSharedShake.short _ len] at size
  have lab : (utf8 "WHIR PoW seed v1").length = 16 := by decide +kernel
  simp only [requestInput,absorb,List.length_append,TranscriptFrame.encode_length,lab,
    TranscriptFrame.littleEndian_length] at size
  have h : tr.input.length = 10 := by omega
  have diff := congrArg (fun x : Input => x[10]?) eq
  change (powInput s n)[10]? = (tr.input ++ TranscriptFrame.encode _)[10]? at diff
  have tag : (utf8 "WHIR-POW-v2").length = 11 := by decide +kernel
  rw [List.getElem?_append_right (by omega),h,Nat.sub_self,powInput,List.append_assoc,
    List.getElem?_append_left (by omega)] at diff
  exact (by decide +kernel : (utf8 "WHIR-POW-v2")[10]? ≠ some 2) diff

theorem unchanged (l : Trace) (x : Input) (fresh : x ∉ keys l)
    (u v : World) (n : ℕ) :
    block (OraclePosterior.override (seen l) u v) x 0 n = block v x 0 n := by
  funext j
  exact OraclePosterior.override_unseen _ _ _ _
    (fun m => fresh (WhirAdaptiveInputs.touched l x _ m))

def exhausted (q : ℕ) : Set World := {w | (answer (mine b tr q) w).2 = none}

theorem exact_failure (grind : b = 17 ∨ b = 18) (q : ℕ) (fit : q ≤ 2^64) :
    law (exhausted b tr q) = WhirPowRetries.miss b ^ q := by
  let next := fun a => pending b (cycle a) q
  have eq : exhausted b tr q =
      {w | True ∧ w ∈ next (answer (seedProgram tr) w)} := by
    ext w
    simp only [exhausted,Set.mem_ofPred_eq,true_and,failed,next,seeded]
  rw [eq,follow (seedProgram tr) (fun _ => True) next (WhirPowRetries.miss b ^ q)]
  · simp
  intro w _
  let a := answer (seedProgram tr) w
  let l := path (seedProgram tr) w
  have len : a.1.length = 32 := by
    unfold a
    rw [seeded]
    exact challenge_length w tr (utf8 "WHIR PoW seed v1") 32
  have same (v : World) (i : ℕ) :
      sha512 (shared (OraclePosterior.override (seen l) w v)) (cycle a i) =
        sha512 (shared v) (cycle a i) := by
    rw [WhirSharedMachine.digest,WhirSharedMachine.digest]
    refine unchanged l (cycle a i) ?_ w v 64
    rw [show l = path (seedProgram tr) w from rfl,seed_keys,List.mem_singleton]
    exact seed_separate a tr len (nonce i)
  have restore : OraclePosterior.override (seen l) w ⁻¹' next a = next a := by
    ext v
    simp only [next,WhirPowRetries.pending_eq,WhirSearchSurvival.avoid,Set.mem_preimage,
      Set.mem_iInter,Set.mem_compl_iff,WhirAdaptiveInputs.pow_hit]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    rw [same]
  change MeasurableSet (next a) ∧ law (OraclePosterior.override (seen l) w ⁻¹' next a) = _
  rw [restore]
  exact ⟨by rw [show next a = _ from WhirPowRetries.pending_eq b (cycle a) q]
            exact WhirSearchSurvival.avoid_measurable _ _,
    WhirPowRetries.before_wrap b grind a q fit⟩

end
end FormalProof4FHE.HasteBoots.WhirGroundQueries
