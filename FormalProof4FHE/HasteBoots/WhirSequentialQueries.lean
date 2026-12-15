module
public import FormalProof4FHE.HasteBoots.WhirPriorQueries
import all Init.Data.String.Defs

@[expose] public section
/-! Sequential framed transcript prefixes can branch on earlier
challenges and checkpoints. Their keys cannot be WHIR seed, digest
or query inputs for the next round. -/
namespace FormalProof4FHE.HasteBoots.WhirSequentialQueries
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirLogSelection (seen)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirGroundQueries (answer mine unused unchanged exhausted)
open WhirPriorQueries (search done)
open WhirMerkleCache (keys keyOf)
open WhirJointQueries (seedPhase powInput queryInput)
open OracleSpec OracleComp
open scoped Classical
noncomputable section

inductive Steps where
  | finish
  | append (label message : Input) (tail : Steps)
  | draw (label : Input) (count : ℕ) (next : Input → Steps)
  | checkpoint (next : Input → Steps)

def program : Steps → Transcript → Program Transcript
  | .finish, tr => .pure tr
  | .append label msg tail, tr => program tail (appendBytes tr label msg)
  | .draw label n next, tr =>
    OracleProgram.bind (NativeTranscriptProgram.challengeBytes tr label n) fun a =>
      program (next a.1) a.2
  | .checkpoint next, tr =>
    OracleProgram.bind (NativeTranscriptProgram.checkpoint tr) fun d => program (next d) tr

def Safe (p : Program Transcript) :=
  ∀ w, 51 < (answer p w).input.length ∧
    ∀ x ∈ keys (path p w), 51 < x.length ∧ x.length < (answer p w).input.length + 41

theorem limits (steps : Steps) (tr : Transcript) (w : World) :
    tr.input.length ≤ (answer (program steps tr) w).input.length ∧
    ∀ x ∈ keys (path (program steps tr) w),
      tr.input.length ≤ x.length ∧ x.length < (answer (program steps tr) w).input.length + 41 := by
  induction steps generalizing tr with
  | finish =>
    exact ⟨le_rfl,fun _ m => (List.not_mem_nil m).elim⟩
  | append label msg tail ih =>
    have le : tr.input.length ≤ (appendBytes tr label msg).input.length := by
      simp [appendBytes,absorb]
    have h := ih (appendBytes tr label msg)
    exact ⟨le.trans h.1,fun x m => ⟨le.trans (h.2 x m).1,(h.2 x m).2⟩⟩
  | draw label n next ih =>
    let a := (challengeBytes (shared w) tr label n).run.1
    have h := ih a.1 a.2
    have le : tr.input.length ≤ (requestInput tr label n).length := by
      simp [requestInput,absorb]
    have endLe : (requestInput tr label n).length ≤ a.2.input.length := by
      simp [a,challenge_state]
    unfold answer path
    rw [program,OracleProgram.run_bind,ObservationReplay.run_bind,
      NativeTranscriptProgram.run_challengeBytes,challenge_observations]
    refine ⟨le.trans (endLe.trans h.1),?_⟩
    intro x hx
    rw [keys,List.filterMap_append,List.mem_append] at hx
    rcases hx with m | m
    · obtain ⟨o,ho,hit⟩ := List.mem_filterMap.mp m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl
      · simp [keyOf] at hit
      simp only [keyOf] at hit
      split at hit
      next =>
        have eq := Option.some.inj hit
        subst x
        exact ⟨le,(endLe.trans h.1).trans_lt (Nat.lt_add_of_pos_right (by decide))⟩
      next => contradiction
    exact ⟨le.trans (endLe.trans (h.2 x m).1),(h.2 x m).2⟩
  | checkpoint next ih =>
    let d := (NativeTranscript.checkpoint (shared w) tr).run.1
    have h := ih d tr
    unfold answer path
    rw [program,OracleProgram.run_bind,ObservationReplay.run_bind,
      NativeTranscriptProgram.run_checkpoint]
    refine ⟨h.1,?_⟩
    intro x hx
    rw [keys,List.filterMap_append,List.mem_append] at hx
    rcases hx with m | m
    · let y := (absorb tr 8 (utf8 "parent checkpoint") []).input
      change x ∈ keys [.start y,.output y 0 (bytes (shared w) y 0 64)] at m
      simp [keys,List.filterMap_cons,keyOf,bytes_length] at m
      subst x
      have label : (utf8 "parent checkpoint").length = 17 := by decide +kernel
      have size : y.length = tr.input.length + 34 := by
        simp [y,absorb,TranscriptFrame.encode_length,label]
      change tr.input.length ≤ y.length ∧ y.length < (answer (program (next d) tr) w).input.length + 41
      omega
    exact h.2 x m

def start (steps : Steps) (protocol : Input) (profile : Digest) :=
  program steps (NativeTranscript.new protocol profile)

theorem safe (steps : Steps) (protocol : Input) (profile : Digest) :
    Safe (start steps protocol profile) := by
  intro w
  have h := limits steps (NativeTranscript.new protocol profile) w
  have lt := WhirSharedShake.new_long protocol profile
  exact ⟨lt.trans_le h.1,fun x m => ⟨lt.trans_le (h.2 x m).1,(h.2 x m).2⟩⟩

def seedKey (tr : Transcript) := requestInput tr (utf8 "WHIR PoW seed v1") 32

theorem seed_length (tr : Transcript) : (seedKey tr).length = tr.input.length + 41 := by
  have lab : (utf8 "WHIR PoW seed v1").length = 16 := by decide +kernel
  simp [seedKey,requestInput,absorb,TranscriptFrame.encode_length,lab,
    TranscriptFrame.littleEndian_length]

theorem later (tr : Transcript) (w : World) (n : WhirJointQueries.Nonce) (t : ℕ) :
    tr.input.length + 41 ≤ (queryInput (seedPhase tr w).run.1 n t).length := by
  rw [← seed_length]
  simp only [seedKey,queryInput,WhirJointQueries.afterNonce,appendBytes,seedPhase,
    challenge_state,requestInput,absorb,List.length_append]
  omega

variable (p : Program Transcript) (b q : ℕ)

def reset (w : World) := OraclePosterior.override (seen (path p w)) w

theorem seed_same (h : Safe p) (w v : World) :
    (seedPhase (answer p w) (reset p w v)).run.1 =
      (seedPhase (answer p w) v).run.1 := by
  let x := seedKey (answer p w)
  have fresh : x ∉ keys (path p w) := fun m =>
    (ne_of_lt ((h w).2 x m).2) (seed_length _)
  have eq : bytes (reset p w v) x 0 32 = bytes v x 0 32 :=
    congrArg List.ofFn (unchanged (path p w) x fresh w v 32)
  change (bytes (reset p w v) x 0 32,
    absorb (absorb (answer p w) 2 _ _) 3 _ (bytes (reset p w v) x 0 32)) = _
  rw [eq]
  rfl

theorem failure_same (h : Safe p) (w : World) :
    reset p w ⁻¹' exhausted b (answer p w) q = exhausted b (answer p w) q := by
  let s := fun v => (seedPhase (answer p w) v).run.1
  have same (v : World) (i : ℕ) :
      sha512 (shared (reset p w v)) (WhirPowRetries.cycle (s v) i) =
        sha512 (shared v) (WhirPowRetries.cycle (s v) i) := by
    rw [WhirSharedMachine.digest,WhirSharedMachine.digest]
    refine unchanged (path p w) _ ?_ w v 64
    intro m
    have len : (s v).1.length = 32 := challenge_length v (answer p w) _ 32
    exact (ne_of_gt ((h w).2 _ m).1)
      (WhirSharedShake.short (s v) len (WhirGroundQueries.nonce i))
  ext v
  simp only [Set.mem_preimage,exhausted,Set.mem_ofPred_eq,WhirGroundQueries.failed,seed_same p h,
    WhirPowRetries.pending_eq,WhirSearchSurvival.avoid,Set.mem_iInter,Set.mem_compl_iff,
    WhirAdaptiveInputs.pow_hit]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact not_congr (congrArg (WhirMachinePrefixes.powPass _) (same v i) |>.to_iff)

theorem failure (h : Safe p) (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) :
    law {w | (answer (search p b q) w).2 = none} = WhirPowRetries.miss b ^ q := by
  have eq : {w | (answer (search p b q) w).2 = none} =
      {w | True ∧ w ∈ exhausted b (answer p w) q} := by
    ext w
    simp only [Set.mem_ofPred_eq,WhirPriorQueries.result,exhausted,true_and]
  rw [eq,WhirGroundQueries.follow p (fun _ => True) (fun tr => exhausted b tr q)
    (WhirPowRetries.miss b ^ q)]
  · simp
  intro w _
  refine ⟨WhirGroundLaw.measurable_exhausted _ _ _,?_⟩
  change law (reset p w ⁻¹' exhausted b (answer p w) q) = _
  rw [failure_same p b q h,WhirGroundQueries.exact_failure b _ grind q fit]

theorem fresh (h : Safe p) (w : World) (n : WhirJointQueries.Nonce) (t : ℕ) :
    queryInput (answer (search p b q) w).1 n t ∉ keys (path (search p b q) w) := by
  rw [WhirPriorQueries.trace,WhirPriorQueries.result,keys,List.filterMap_append,List.mem_append]
  rintro (old|new)
  · rw [WhirGroundQueries.answer_eq] at old
    exact (not_lt_of_ge (later (answer p w) w n t)) ((h w).2 _ old).2
  exact unused b _ q t w n new

variable (bits t : ℕ)

def queries (w : World) :=
  let a := answer (search p b q) w
  WhirGroundLaw.draws bits t a.1 (a.2.getD 0) w

theorem uniform (h : Safe p) (fits : bits ≤ 64) (keep : WhirPriorQueries.Result → Prop)
    (event : WhirGroundLaw.Draws bits t → Prop) :
    law {w | keep (answer (search p b q) w) ∧ event (queries p b q bits t w)} =
      law {w | keep (answer (search p b q) w)} *
        Pr{let d ← $ᵗ (WhirGroundLaw.Draws bits t)}[event d] :=
  WhirGroundLaw.post bits t (search p b q) keep Prod.fst (fun a => a.2.getD 0)
    fits event (fun w => fresh p b q h w _ t)

theorem sequential (steps : Steps) (protocol : Input) (profile : Digest)
    (fits : bits ≤ 64) (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (event : WhirGroundLaw.Draws bits t → Prop) :
    let pre := start steps protocol profile
    law {w | done (answer (search pre b q) w) ∧ event (queries pre b q bits t w)} =
      (1 - WhirPowRetries.miss b ^ q) *
        Pr{let d ← $ᵗ (WhirGroundLaw.Draws bits t)}[event d] := by
  intro pre
  have h : Safe pre := safe steps protocol profile
  have eq : {w | done (answer (search pre b q) w)} =
      {w | (answer (search pre b q) w).2 = none}ᶜ := rfl
  rw [uniform pre b q bits t h fits done event,eq,prob_compl_eq_one_sub
    (WhirGroundLaw.measurable_choice (search pre b q) (fun a => a.2 = none)),
    failure pre b q h grind fit]

end
end FormalProof4FHE.HasteBoots.WhirSequentialQueries
