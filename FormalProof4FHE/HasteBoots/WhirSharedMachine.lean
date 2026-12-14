module
public import FormalProof4FHE.HasteBoots.TypedFieldRequest
public import FormalProof4FHE.HasteBoots.WhirGoldFour

@[expose] public section

/-! Shared SHAKE256-512 semantics for mixed oracle programs. Each hash
uses bytes 0..63 of the same stream as transcript reads. The auxiliary
state retains the original request tags for arbitrary history selectors. -/
namespace FormalProof4FHE.HasteBoots.WhirSharedMachine

open InputIndexedOracle NativeTranscript OracleMachine WhirJointQueries
open NativeRootMessage (Digest)
noncomputable section

def shared (u : World) : World
  | .inl c => u (.inl c)
  | .inr (x,j) => block u x 0 64 j

theorem digest (u : World) (x : Input) :
    sha512 (shared u) x = block u x 0 64 := rfl

theorem stream (u : World) (x : Input) (offset count : ℕ) :
    bytes (shared u) x offset count = bytes u x offset count := rfl

def asDigest (l : Input) : Digest := fun i => l[i.val]?.getD 0

theorem asDigest_bytes (u : World) (x : Input) :
    asDigest (bytes u x 0 64) = block u x 0 64 := by
  funext i
  simp only [asDigest,bytes,List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta,Option.getD_some]

def view : Observation → Observation
  | .hash x d => .output x 0 d
  | o => o

variable {S A : Type} (step : S → Command S A)

def compile (state : Log S) : Command (Log S) (Log A) :=
  match step state.1 with
  | .done a => .done (a,state.2)
  | .start x s => .start x (s,state.2 ++ [.start x])
  | .read x i n k => .read x i n fun l => (k l,state.2 ++ [.output x i l])
  | .hash x k => .read x 0 64 fun l => (k (asDigest l),state.2 ++ [.hash x l])

def attach (log : List Observation) : S ⊕ A → Log S ⊕ Log A
  | .inl s => .inl (s,log)
  | .inr a => .inr (a,log)

def pack (log : List Observation) (h : Log (S ⊕ A)) : Log (Log S ⊕ Log A) :=
  (attach (log ++ h.2) h.1,h.2.map view)

def original : Log (Log S ⊕ Log A) → Log (S ⊕ A)
  | (.inl (s,l),_) => (.inl s,l)
  | (.inr (a,l),_) => (.inr a,l)

theorem unpack (h : Log (S ⊕ A)) : original (pack [] h) = h := by
  rcases h with ⟨s|a,l⟩ <;> simp [pack,original,attach]

def history (q : ℕ) (s : S) (u : World) :=
  (OracleProgram.run (take step q s) (shared u)).run

theorem simulation (q : ℕ) (s : S) (log : List Observation) (u : World) :
    (OracleProgram.run (take (compile step) q (s,log)) u).run =
      pack log (history step q s u) := by
  unfold history
  induction q generalizing s log with
  | zero =>
    cases h : step s <;> simp only [take,compile,h,OracleProgram.run,CanonicalTranscriptSampler.run_pure,pack,List.append_nil,attach,List.map_nil]
  | succ q ih =>
    cases h : step s with
    | done a => simp only [take,compile,h,OracleProgram.run,CanonicalTranscriptSampler.run_pure,pack,List.append_nil,attach,List.map_nil]
    | start x t =>
      simp only [take,compile,h,OracleProgram.run,ObservationReplay.run_bind,
        ObservationReplay.start, WriterT.run_mk,ih,pack,List.append_assoc,List.singleton_append,
        List.map_cons, view]
    | read x i n k =>
      simp only [take,compile,h,OracleProgram.run,ObservationReplay.run_bind,
        ObservationReplay.read, WriterT.run_mk,stream,ih,pack,List.append_assoc,List.singleton_append,
        List.map_cons, view]
    | hash x k =>
      simp only [take,compile,h,OracleProgram.run,ObservationReplay.run_bind,
        ObservationReplay.read,ObservationReplay.hash, WriterT.run_mk,digest,asDigest_bytes,ih,pack,
        List.append_assoc,List.singleton_append,List.map_cons, view]
      rfl

def exposed (x : Input) : Observation → Bool
  | .start _ => false
  | .output y _ l | .hash y l => decide (y = x ∧ 0 < l.length)

theorem exposure (x : Input) (l : List Observation) :
    CausalStreamExposure.seen (l.map view) x = l.any (exposed x) := by
  induction l with
  | nil => rfl
  | cons o tail ih =>
    unfold CausalStreamExposure.seen at *
    cases o <;> simp only [List.map_cons,List.any_cons,ih] <;> rfl

def first (h : Log (S ⊕ A)) : Option Input :=
  match CausalSeedExposure.request step h.1 with
  | some (.read x _ n) => if 0 < n ∧ h.2.any (exposed x) = false then some x else none
  | some (.hash x) => if h.2.any (exposed x) = false then some x else none
  | _ => none

theorem first_eq (h : Log (S ⊕ A)) :
    CausalStreamExposure.firstRead (compile step) (pack [] h) = first step h := by
  rcases h with ⟨s|a,l⟩
  · cases e : step s <;>
      simp [CausalStreamExposure.firstRead,pack,attach,first,CausalSeedExposure.request,
        compile,e,exposure]
  · rfl

theorem counts (q : ℕ) (s : S) (u : World) :
    (OracleProgram.run (take (compile step) q (s,[])) u).run.2.length =
    (history step q s u).2.length := by
  rw [simulation]
  simp [pack]

open WhirGoldFour
def risk (limit : ℕ) (choose : Log (S ⊕ A) → Attempt) (h : Log (S ⊕ A)) (u : World) :=
  let a := choose h
  (first step h = some a.source.pending.input ∧
    a.N ≤ limit ∧ (∀ i j, a.xs i j ≠ 0) ∧ a.sent.boolean = a.claim) ∧ a.bad u

theorem risk_eq (limit : ℕ) (choose : Log (S ⊕ A) → Attempt) (h : Log (S ⊕ A)) (u : World) :
    failure (compile step) limit (choose ∘ original) (pack [] h) u ↔ risk step limit choose h u := by
  unfold WhirGoldFour.failure
  rw [Function.comp_apply,unpack]
  simp only [Attempt.eligible, first_eq,risk]

theorem collect_shared (p fuel : ℕ) (s : NativeFieldVector.State) (u : World) :
    NativeFieldVector.execute p fuel s (shared u) = NativeFieldVector.execute p fuel s u := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have same : CanonicalTranscriptSampler.executePrefix p 1 s.phase (shared u) =
        CanonicalTranscriptSampler.executePrefix p 1 s.phase u := by
      simp only [CanonicalTranscriptSampler.executePrefix,drawField,stream]
      rfl
    simp only [NativeFieldVector.execute,same,ih]

theorem values_shared (fuel count : ℕ) (phase : FieldPhase) (u : World) :
    values fuel count phase (shared u) = values fuel count phase u := by
  simp only [values, NativeFieldVectorLaw.values,collect_shared]

theorem bad_shared (a : Attempt) (u : World) : a.bad (shared u) ↔ a.bad u := by
  simp only [Attempt.bad,values_shared]

theorem search (s : S) (q limit : ℕ) (choose : Fin q → Log (S ⊕ A) → Attempt) :
    law {u | ∃ i : Fin q, risk step limit (choose i) (history step i s u) (shared u)} ≤
      (q : ENNReal) * (((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size) := by
  refine (MeasureTheory.measure_mono ?_).trans
    (WhirGoldFour.search (compile step) (s,[]) q limit (fun i => choose i ∘ original))
  rintro u ⟨i,h⟩
  refine ⟨i,?_⟩
  rw [simulation,risk_eq]
  exact ⟨h.1,(bad_shared _ u).mp h.2⟩

open WhirParameters WhirClassicalRounds LiftWhirAndGkr

theorem schedule_search (s : S) (q : ℕ) (choose : Fin q → Log (S ⊕ A) → Attempt)
    (sched : WhirSchedule) (fits : Fits sched) (r : Fin sched.numRounds) :
    law {u | ∃ i : Fin q, risk step (2^indexBits sched r) (choose i)
        (history step i s u) (shared u)} ≤ (q : ENNReal) * (1 / 2^236) :=
  (search step s q _ choose).trans (mul_le_mul_of_nonneg_left
    (WhirGoldFour.numeric _ (Nat.pow_le_pow_right (by decide) (fits r))) bot_le)

/-- A positive read anywhere on an input, including the first 64 bytes
requested through the digest interface, exposes that stream. -/
def seen (x : Input) (q : ℕ) (s : S) (u : World) :=
  (history step q s u).2.any (exposed x)

theorem zero_log (s : S) (u : World) : (OracleProgram.run (take step 0 s) u).run.2 = [] := by
  cases h : step s <;> simp only [take,h,OracleProgram.run,CanonicalTranscriptSampler.run_pure]

theorem just_exposed (h : Log (S ⊕ A)) (x : Input) (u : World)
    (before : h.2.any (exposed x) = false)
    (touched : (OracleProgram.run (resume step 1 h.1) (shared u)).run.2.any (exposed x) = true) :
    first step h = some x := by
  rcases h with ⟨s|a,l⟩
  · change l.any (exposed x) = false at before
    cases e : step s with
    | done a =>
      simp only [resume,take,e,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at touched
      contradiction
    | start y t =>
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,ObservationReplay.start,
        WriterT.run_mk,zero_log] at touched
      contradiction
    | read y i n k =>
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,ObservationReplay.read,
        WriterT.run_mk,zero_log] at touched
      simp [exposed,bytes] at touched
      obtain ⟨rfl,hn⟩ := touched
      simp [first,CausalSeedExposure.request,e,hn,before]
    | hash y k =>
      simp only [resume,take.eq_2,e,OracleProgram.run,ObservationReplay.run_bind,ObservationReplay.hash,
        WriterT.run_mk,zero_log] at touched
      simp [exposed] at touched
      subst y
      simp [first,CausalSeedExposure.request,e,before]
  · simp only [resume,OracleProgram.run,CanonicalTranscriptSampler.run_pure] at touched
    contradiction

theorem first_observation (x : Input) (q : ℕ) (s : S) (u : World)
    (hit : seen step x q s u = true) :
    ∃ i : Fin q, first step (history step i s u) = some x := by
  induction q with
  | zero =>
    unfold seen history at hit
    rw [zero_log] at hit
    contradiction
  | succ q ih =>
    cases prev : seen step x q s u with
    | true =>
      obtain ⟨i,hi⟩ := ih prev
      exact ⟨i.castSucc,hi⟩
    | false =>
      refine ⟨⟨q,by omega⟩,just_exposed step (history step q s u) x u prev ?_⟩
      unfold seen history at hit prev
      rw [take_resume, OracleProgram.run_bind, ObservationReplay.run_bind] at hit
      unfold history
      simpa only [List.any_append,prev,Bool.false_or] using hit

open NativeFields (goldilocksModulus)
open TypedFieldRequest (scalarValue scalarPhase)

def label := utf8 "WHIR sumcheck alpha v1"

def phase (profile : Digest) (pre : Input) :=
  scalarPhase goldilocksModulus 4 7 ⟨pre,profile⟩ label

def key (profile : Digest) (pre : Input) := (phase profile pre).pending.input

theorem key_inj (profile : Digest) : Function.Injective (key profile) := by
  intro x y h
  unfold key phase scalarPhase beginField NativeExtensionRequest.prepare
    TypedFieldRequest.prepare appendBytes absorb at h
  simp only [WriterT.run_mk] at h
  exact List.append_cancel_right (List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right h)))

def typed (profile : Digest) (pre : Input) (fuel : ℕ) :=
  TypedFieldRequest.extension goldilocksModulus 4 7 fuel ⟨pre,profile⟩ .scalar label 1

theorem completed (profile : Digest) (pre : Input) (fuel : ℕ) (u : World)
    (st : NativeFieldVector.State) (tr : Transcript)
    (finished : (OracleProgram.run (typed profile pre fuel) u).run.1 = .finished st tr) :
    values fuel 1 (phase profile pre) u = some (fun _ => scalarValue basis st.values) := by
  have eq := NativeFieldVectorLaw.finished_values goldilocksModulus fuel 4
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,profile⟩ .scalar) 4 7)
    label u st tr finished
  unfold values phase scalarPhase
  rw [eq, Option.map_some]
  congr 1
  funext j
  rw [Subsingleton.elim j 0]
  unfold CanonicalExtensionSampler.assemble scalarValue
  congr 1

def instanceAt (profile : Digest) (data : Input → Attempt) (pre : Input) : Attempt :=
  { data pre with source := phase profile pre }

def select (profile : Digest) (data : Input → Attempt) (h : Log (S ⊕ A)) : Attempt :=
  instanceAt profile data (Function.invFun (key profile) ((first step h).getD []))

theorem select_eq (profile : Digest) (data : Input → Attempt) (h : Log (S ⊕ A)) (pre : Input)
    (found : first step h = some (key profile pre)) :
    select step profile data h = instanceAt profile data pre := by
  unfold select
  rw [found,Option.getD_some,Function.leftInverse_invFun (key_inj profile) pre]

def valid (limit : ℕ) (a : Attempt) :=
  a.N ≤ limit ∧ (∀ i j, a.xs i j ≠ 0) ∧ a.sent.boolean = a.claim

def loses (a : Attempt) (α : K) :=
  (a.claim ≠ a.honest.boolean ∧ a.sent.atPoint α = a.honest.atPoint α) ∨
    collapse a.xs a.v a.w α

/-- The challenge is taken from a completed typed native request, including
its receipt. No fixed upper bound on the collector budget is imposed. -/
def target (profile : Digest) (data : Input → Attempt) (limit : ℕ) (pre : Input) (u : World) :=
  valid limit (data pre) ∧ ∃ fuel st tr,
    (OracleProgram.run (typed profile pre fuel) u).run.1 = .finished st tr ∧
    loses (data pre) (scalarValue basis st.values)

theorem target_bad (profile : Digest) (data : Input → Attempt) (limit : ℕ) (pre : Input) (u : World)
    (hit : target profile data limit pre u) : (instanceAt profile data pre).bad u := by
  obtain ⟨_,fuel,st,tr,done,bad⟩ := hit
  refine ⟨fuel,?_⟩
  simp only [instanceAt,completed profile pre fuel u st tr done,Option.elim_some]
  exact bad

/-- Count every input observed by an arbitrary adaptive mixed-oracle
execution. Prefix-dependent data is fixed by the transcript bytes. -/
theorem prequeries (s : S) (q limit : ℕ) (profile : Digest) (data : Input → Attempt) :
    law {u | ∃ pre, seen step (key profile pre) q s u = true ∧
        target profile data limit pre (shared u)} ≤
      (q : ENNReal) * (((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size) := by
  refine (MeasureTheory.measure_mono ?_).trans
    (search step s q limit (fun _ => select step profile data))
  rintro u ⟨pre,h,hit⟩
  obtain ⟨i,hi⟩ := first_observation step _ q s u h
  refine ⟨i,?_⟩
  unfold risk
  rw [select_eq step profile data _ pre hi]
  exact ⟨⟨hi,hit.1⟩,target_bad _ _ _ _ _ hit⟩

abbrev Saved (S A : Type) := Log S ⊕ Log A

def recover (v : Saved S A) : Log (S ⊕ A) := original (v,[])

theorem recover_pack (h : Log (S ⊕ A)) : recover (pack [] h).1 = h := by
  rcases h with ⟨s|a,l⟩ <;> simp [recover,pack,attach,original]

def saved (s : S) (q : ℕ) (u : World) : Execution (Saved S A ⊕ Unit) :=
  OracleProgram.run (take (compile step) q (s,[])) u >>= fun v => pure (.inl v)

theorem saved_replay (s : S) (q : ℕ) : ObservationReplay.Replayable (saved step s q) :=
  ObservationReplay.bind_replay (OracleProgram.run_replay (take (compile step) q (s,[])))
    (next := fun v _ => pure (Sum.inl v : Saved S A ⊕ Unit)) (fun _ => ObservationReplay.pure_replay _)

theorem saved_run (s : S) (q : ℕ) (u : World) :
    (saved step s q u).run =
      (.inl (pack [] (history step q s u)).1,(history step q s u).2.map view) := by
  simp only [saved, ObservationReplay.run_bind,simulation,CanonicalTranscriptSampler.run_pure,
    List.append_nil,pack]

def probe (profile : Digest) (out : Log (S ⊕ A) → Input) (v : Saved S A) :
    Command (Saved S A) Unit :=
  .read (key profile (out (recover v))) 0 1 (fun _ => v)

def finalAttempt (profile : Digest) (data : Input → Attempt) (out : Log (S ⊕ A) → Input)
    (h : Log (Saved S A ⊕ Unit)) : Attempt :=
  match h.1 with
  | .inl v => instanceAt profile data (out (recover v))
  | .inr _ => data []

theorem fresh_guess (s : S) (q limit : ℕ) (profile : Digest) (data : Input → Attempt)
    (out : Log (S ⊕ A) → Input) :
    law {u | let pre := out (history step q s u)
             seen step (key profile pre) q s u = false ∧ target profile data limit pre (shared u)} ≤
      ((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size := by
  refine (MeasureTheory.measure_mono ?_).trans
    (WhirGoldFour.adaptive (probe profile out) (saved_replay step s q) limit (finalAttempt profile data out))
  rintro u ⟨unseen,hit⟩
  simp only [Set.mem_ofPred_eq,saved_run,WhirGoldFour.failure,finalAttempt,recover_pack]
  refine ⟨⟨?_,hit.1⟩,(bad_shared _ u).mp (target_bad _ _ _ _ _ hit)⟩
  unfold seen at unseen
  simp [CausalStreamExposure.firstRead,CausalSeedExposure.request,probe,recover_pack,exposure,
    instanceAt,key] at unseen ⊢
  exact unseen

/-- The typed descriptor encodes the multiplication table of the
actual quartic basis. -/
theorem descriptor :
    NativeExtensionDescriptor.basisDescriptor basis = NativeExtensionDescriptor.descriptor 4 7 := by
  apply NativeExtensionDescriptor.basisDescriptor_eq (by decide : 1 < goldilocksModulus) 7 (by decide)
    basis (AdjoinRoot.root quartic) basis_power
  exact root_X_pow_sub_C_pow 4 (7 : NativeFields.Goldilocks)

/-- Prefix selection may follow arbitrary partial queries, digest
queries and repeated probes. One last unobserved output is allowed. -/
theorem typed_search (s : S) (q limit : ℕ) (profile : Digest) (data : Input → Attempt)
    (out : Log (S ⊕ A) → Input) :
    law {u | target profile data limit (out (history step q s u)) (shared u)} ≤
      ((q+1 : ℕ) : ENNReal) * (((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size) := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine (MeasureTheory.measure_mono ?_).trans ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add (prequeries step s q limit profile data) (fresh_guess step s q limit profile data out)))
  intro u hit
  cases h : seen step (key profile (out (history step q s u))) q s u with
  | true => exact Or.inl ⟨_,h,hit⟩
  | false => exact Or.inr ⟨h,hit⟩

theorem typed_schedule (s : S) (q : ℕ) (profile : Digest) (data : Input → Attempt)
    (out : Log (S ⊕ A) → Input) (sched : WhirSchedule) (fits : Fits sched)
    (r : Fin sched.numRounds) :
    law {u | target profile data (2^indexBits sched r) (out (history step q s u)) (shared u)} ≤
      ((q+1 : ℕ) : ENNReal) * (1 / 2^236) :=
  (typed_search step s q _ profile data out).trans (mul_le_mul_of_nonneg_left
    (WhirGoldFour.numeric _ (Nat.pow_le_pow_right (by decide) (fits r))) bot_le)
end
end FormalProof4FHE.HasteBoots.WhirSharedMachine
