module
public import FormalProof4FHE.HasteBoots.WhirScopedReplay

@[expose] public section
/-! Complete the residual auxiliary observations after acceptance. The
schedule is computed from the observed log alone. -/
namespace FormalProof4FHE.HasteBoots.WhirAuxFinish
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirSharedMachine (history shared view seen)
open WhirMerkleCache (keys mem_keys prefix_seen)
open WhirDigestFinish (entry missing fetch fetch_eq)
open WhirLoggedColumns (relevant)
open WhirScopedReplay (Scope auxiliary window earlyCovered finished record)
open WhirPreludeCases (tape)
open WhirLookupRegistration (monitor monitored)
open OracleProgram (Program run)
open scoped Classical

section
variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (select : S ⊕ R → Scope)

def gap (w : World) (x : Input) :=
  ¬ relevant x ∧ auxiliary (select (history step q start w).1).ctx x ∧
    seen step x (window step start q select w) start w = true ∧
    ∃ i < 64, .inl (x,i) ∉ footprint ((history step q start w).2.map view)

def extra (w : World) :=
  (keys (history step q start w).2).dedup.filter (fun x => decide (gap step start q select w x))

theorem distinct (w : World) : (extra step start q select w).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

theorem member (w : World) (x : Input) :
    x ∈ extra step start q select w ↔ gap step start q select w x := by
  rw [extra,List.mem_filter,List.mem_dedup,decide_eq_true_eq,and_iff_right_of_imp]
  intro h
  have le : window step start q select w ≤ q := by
    unfold window WhirStoppedCache.before
    apply WhirMerkleCache.cut_le
  exact (mem_keys _ _).mpr (prefix_seen step start le w x h.2.2.1)

theorem empty_iff (w : World) :
    extra step start q select w = [] ↔ earlyCovered step start q select w := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [member,gap,earlyCovered,not_and,not_exists,not_not]

theorem split_count {A : Type} (xs : List A) (p r : A → Bool)
    (apart : ∀ x, p x = true → r x = true → False) :
    (xs.filter p).length + (xs.filter r).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hr : r x
    all_goals simp only [List.filter_cons,hp,hr,↓reduceIte,Bool.false_eq_true,List.length_cons]
    all_goals first | omega | exact (apart x hp hr).elim

theorem joint_count (w : World) :
    (missing (history step q start w).2).length + (extra step start q select w).length ≤
      (history step q start w).2.length := by
  unfold missing extra
  refine (split_count _ _ _ ?_).trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _))
  intro x h k
  exact (of_decide_eq_true k).1 (of_decide_eq_true h).1

theorem schedule (u v : World) (h : Agrees v (finished step start q u)) :
    extra step start q select v = extra step start q select u := by
  rw [finished,List.map_append,agrees_append] at h
  have hist := WhirScopedReplay.prefixes step start q h.1
  have win := WhirScopedReplay.window_eq step start q select hist
  have le : window step start q select u ≤ q := by
    unfold window WhirStoppedCache.before
    apply WhirMerkleCache.cut_le
  unfold extra gap seen
  rw [hist q le_rfl,win,hist _ le]

def augmented (w : World) :=
  finished step start q w ++ (extra step start q select w).map (fun x => view (entry w x))

theorem cover (w : World)
    (valid : ∀ x, (select (history step q start w).1).final x → relevant x) :
    footprint (record step start q select w) ⊆ footprint (augmented step start q select w) := by
  intro c m
  obtain ⟨⟨x,i⟩,rfl⟩ := WhirScopedReplay.only_stream step start q select _
    (WhirScopedReplay.present step start q select w) c m
  have old : footprint (finished step start q w) ⊆ footprint (augmented step start q select w) := by
    intro d hd
    obtain ⟨o,ho,hit⟩ := Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp ho)),hit⟩
  by_cases actual : .inl (x,i) ∈ footprint ((history step q start w).2.map view)
  · apply old
    obtain ⟨o,ho,hit⟩ := Finset.mem_biUnion.mp actual
    rw [finished,List.map_append]
    exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp ho)),hit⟩
  obtain ⟨small,yes,need⟩ := (WhirScopedReplay.added step start q select w x i actual).mp m
  by_cases rel : relevant x
  · exact old (WhirScopedReplay.fetched step start q w x yes rel i small)
  have key : x ∈ extra step start q select w := by
    rcases need with h | ⟨h | h,early⟩
    · exact (rel (valid x h)).elim
    · exact (rel (WhirScopedReplay.branch_relevant h)).elim
    exact (member step start q select w x).mpr ⟨rel,h,early,i,small,actual⟩
  refine Finset.mem_biUnion.mpr ⟨view (entry w x),List.mem_toFinset.mpr
    (List.mem_append_right _ (List.mem_map.mpr ⟨x,key,rfl⟩)),?_⟩
  exact Finset.mem_image.mpr ⟨i,by simpa [bytes] using small,by simp⟩


/-- Any list of whole-digest requests appended to this verifier log
that covers the replay footprint must contain every scheduled input. -/
theorem necessary (w : World) (xs : List Input)
    (covers : footprint (record step start q select w) ⊆
      footprint (finished step start q w ++ xs.map (fun x => view (entry w x)))) :
    extra step start q select w ⊆ xs := by
  intro x hx
  obtain ⟨no,aux,early,i,small,absent⟩ := (member step start q select w x).mp hx
  have le : window step start q select w ≤ q := by
    unfold window WhirStoppedCache.before
    apply WhirMerkleCache.cut_le
  have m := covers ((WhirScopedReplay.added step start q select w x i absent).mpr
    ⟨small,prefix_seen step start le w x early,.inr ⟨.inr aux,early⟩⟩)
  obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp m
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with old | appended
  · rw [finished,List.map_append] at old
    rcases List.mem_append.mp old with actual | added
    · exact (absent (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr actual,hc⟩)).elim
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp added
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hc
    have key : y = x := congrArg Prod.fst (Sum.inl.inj eq)
    subst y
    exact (no (of_decide_eq_true (List.mem_filter.mp hy).2).1).elim
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp appended
  obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hc
  have key : y = x := congrArg Prod.fst (Sum.inl.inj eq)
  exact key ▸ hy

theorem minimal (w : World) (xs : List Input)
    (covers : footprint (record step start q select w) ⊆
      footprint (finished step start q w ++ xs.map (fun x => view (entry w x)))) :
    (extra step start q select w).length ≤ xs.length :=
  (List.subperm_of_subset (distinct step start q select w)
    (necessary step start q select w xs covers)).length_le

variable {A : Type} (p : Program (Option A))

/-- Observe the existing verifier, then issue the missing auxiliary
hash requests only for an accepted result. No reply changes that result. -/
def complete : Program (Option A) :=
  OracleProgram.bind (monitor p (fun obs res => (res,obs))) fun h =>
    if h.1.isSome then
      OracleProgram.bind (fetch (extra step start q select (tape h.2)) (fun _ => none))
        fun _ => .pure h.1
    else .pure h.1

variable (logs : ∀ w, (run p (shared w)).run.2.map view = finished step start q w)

include logs in
theorem exact_run (w : World) :
    let r := (run p (shared w)).run
    (run (complete step start q select p) (shared w)).run =
      (r.1,r.2 ++ (if r.1.isSome then extra step start q select w else []).map (entry w)) := by
  intro r
  have ok := WhirScalarEvidence.mapped _ (WhirPreludeCases.truthful ((OracleProgram.run_replay p).truthful (shared w)))
  rw [logs w] at ok
  have eq := schedule step start q select w _ ok
  rw [complete,OracleProgram.run_bind,ObservationReplay.run_bind,monitored]
  dsimp only [r]
  split
  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,fetch_eq,eq,
      show ∀ a : Option A, (run (.pure a) (shared w)).run = (a,[]) from fun _ => rfl,List.append_nil]
  · simp only [List.map_nil,List.append_nil,
      show ∀ a : Option A, (run (.pure a) (shared w)).run = (a,[]) from fun _ => rfl]

include logs in
theorem calls (w : World) :
    (run (complete step start q select p) (shared w)).run.2.length ≤ 2*q := by
  have len := congrArg List.length (logs w)
  simp only [finished,List.length_map,List.length_append] at len
  have joint := joint_count step start q select w
  have cap : (history step q start w).2.length ≤ q :=
    OracleMachineExposure.log_length_le step q start (shared w)
  rw [exact_run step start q select p logs]
  simp only [List.length_append,List.length_map]
  split
  · omega
  · rw [List.length_nil]; omega

include logs in
theorem unchanged (w : World) :
    (run (complete step start q select p) (shared w)).run = (run p (shared w)).run ↔
      (run p (shared w)).run.1 = none ∨ earlyCovered step start q select w := by
  rw [exact_run step start q select p logs]
  rw [Prod.ext_iff]
  cases (run p (shared w)).run.1 <;> simp [empty_iff]

include logs in
theorem accepted (w : World) (yes : (run p (shared w)).run.1 ≠ none) :
    (run (complete step start q select p) (shared w)).run.2.map view =
      augmented step start q select w := by
  have some := Option.isSome_iff_ne_none.mpr yes
  rw [exact_run step start q select p logs]
  simp only [some,↓reduceIte,List.map_append,logs,List.map_map,Function.comp_def,augmented]

include logs in
theorem replay_record (w v : World) (yes : (run p (shared w)).run.1 ≠ none)
    (valid : ∀ x, (select (history step q start w).1).final x → relevant x)
    (same : ∀ c ∈ footprint ((run (complete step start q select p) (shared w)).run.2.map view),
      v c = w c) :
    record step start q select v = record step start q select w := by
  rw [accepted step start q select p logs w yes] at same
  exact congrArg Prod.snd (replay_of_same (WhirScopedReplay.replay step start q select) w v
    (fun c m => same c (cover step start q select w valid m)))

include logs in
/-- One event determined by the scoped record and impossible on
rejection can be tested by replaying the observed log on a zero-filled tape. -/
theorem copied (event : Set World)
    (det : ∀ w v, record step start q select w = record step start q select v →
      w ∈ event → v ∈ event)
    (hit : ∀ w ∈ event, (run p (shared w)).run.1 ≠ none)
    (valid : ∀ w x, (select (history step q start w).1).final x → relevant x) (w : World) :
    tape (run (complete step start q select p) (shared w)).run.2 ∈ event ↔ w ∈ event := by
  let c := complete step start q select p
  let obs := (run c (shared w)).run.2
  have truth : Agrees (shared w) obs := (OracleProgram.run_replay c).truthful _
  have agree := WhirPreludeCases.filled (WhirScalarEvidence.mapped obs truth)
  by_cases yes : (run p (shared w)).run.1 ≠ none
  · have eq := replay_record step start q select p logs w (tape obs) yes (valid w) agree
    exact ⟨det _ _ eq,det _ _ eq.symm⟩
  have same := congrArg Prod.fst
    ((OracleProgram.run_replay c).replay (shared w) (shared (tape obs))
      (WhirPreludeCases.truthful truth))
  unfold c at same
  rw [exact_run step start q select p logs,exact_run step start q select p logs] at same
  exact iff_of_false (fun h => hit (tape obs) h (same.trans (not_not.mp yes))) (fun h => yes (hit w h))

end

open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude)
open WhirStageReader (Spec planAt)
open WhirRootRegistration (Registry)
open WhirMainStages (Machine)
open WhirPointwiseAudit (failure)
open WhirExtractionReplay (core)
open WhirScopedReplay (active observations_eq active_valid failure_stable)

variable {n m index : ℕ}
section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def verifier :=
  complete (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
    (active d ctx left right lc rc rl rr)
    (WhirInputAudit.verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)

theorem preserves (w : World) :
    let old := (run (WhirInputAudit.verifier l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc) (shared w)).run
    let new := (run (verifier l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc) (shared w)).run
    new.1 = old.1 ∧ old.2 <+: new.2 ∧ new.2.length ≤ 2*budget ∧
      (new = old ↔ old.1 = none ∨ earlyCovered (WhirRepresentative.step k)
        (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
        (active d ctx left right lc rc rl rr) w) := by
  intro old new
  have logs := observations_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  unfold WhirScopedReplay.observations at logs
  refine ⟨?_,?_,calls _ _ _ _ _ logs w,unchanged _ _ _ _ _ logs w⟩
  · dsimp only [new,old,verifier]
    rw [exact_run _ _ _ _ _ logs w]
  · dsimp only [new,old,verifier]
    rw [exact_run _ _ _ _ _ logs w]
    exact ⟨_,rfl⟩

/-- Failure is evaluated on the returned log alone. -/
def observed : Set World :=
  {w | tape (run (verifier l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc) (shared w)).run.2 ∈
    failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc}

theorem observed_eq :
    observed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc =
      failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  ext w
  have logs := observations_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  unfold WhirScopedReplay.observations at logs
  refine copied _ _ _ _ _ logs _
    (failure_stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)
    ?_ (fun _ => active_valid d ctx left right lc rc rl rr _) w
  rintro v ⟨a,p,o,accept,_⟩
  unfold WhirPointwiseAudit.Accepts at accept
  rw [accept]
  simp

theorem risk (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    law (observed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ 1 / 2^80 := by
  rw [observed_eq]
  exact WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hn fl fr

end

section
variable {A : Type} (p : Program (Option A))

def cell (obs : List Observation) := assignment (footprint (obs.map view)) (tape obs)

theorem cell_eq (obs : List Observation) (m : obs ∈ WhirPreludeCases.logs p) :
    cell obs = {v | (run p (shared v)).run.2 = obs} := by
  obtain ⟨u,a,h⟩ := WhirPreludeCases.realized.mp m
  have raw : Agrees (shared u) obs := by
    rw [← show (run p (shared u)).run.2 = obs from congrArg Prod.snd h]
    exact (OracleProgram.run_replay p).truthful _
  have fixed := WhirScalarEvidence.mapped _ (WhirPreludeCases.truthful raw)
  ext v
  constructor
  · intro hv
    have mapped := agrees_of_same (tape obs) v _ fixed hv
    have truth : Agrees (shared v) obs := by
      intro o ho
      have actual := mapped _ (List.mem_map_of_mem ho)
      cases o with
      | start => trivial
      | output => exact actual
      | hash x d =>
        have r := raw _ ho
        change List.ofFn (block u x 0 64) = d at r
        change bytes v x 0 d.length = d at actual
        rw [show d.length = 64 by rw [← r,List.length_ofFn]] at actual
        exact actual
    have hit : (run p (shared u)).run.2 = obs := congrArg Prod.snd h
    rw [← hit] at truth
    exact (congrArg Prod.snd ((OracleProgram.run_replay p).replay _ _ truth)).trans hit
  · intro hv
    change (run p (shared v)).run.2 = obs at hv
    have actual := (OracleProgram.run_replay p).truthful (shared v)
    rw [hv] at actual
    exact fun c hc => (WhirPreludeCases.filled (WhirScalarEvidence.mapped _ actual) c hc).symm

theorem sum_mass (μ : Measure World) (event : Set World)
    (determined : ∀ w, tape (run p (shared w)).run.2 ∈ event ↔ w ∈ event)
    (hit : ∀ w ∈ event, (run p (shared w)).run.1 ≠ none) :
    μ event = ∑ obs ∈ (WhirPreludeCases.logs p).filter (fun obs => tape obs ∈ event),
      μ (cell obs) := by
  let ls := (WhirPreludeCases.logs p).filter (fun obs => tape obs ∈ event)
  have sub : ls ⊆ WhirPreludeCases.logs p := Finset.filter_subset _ _
  have cover : event = ⋃ l ∈ ls, cell l := by
    ext w
    constructor
    · intro h
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr (hit w h))
      have mem := WhirPreludeCases.success (p := p) (w := w) (a := a) ha
      refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨mem,(determined w).mpr h⟩,?_⟩
      rw [cell_eq p _ mem]
      exact rfl
    · intro h
      obtain ⟨l,m,incl⟩ := Set.mem_iUnion₂.mp h
      rw [cell_eq p _ (sub m)] at incl
      change (run p (shared w)).run.2 = l at incl
      apply (determined w).mp
      rw [incl]
      exact (Finset.mem_filter.mp m).2
  have dis : Set.PairwiseDisjoint ↑ls cell := by
    intro i hi j hj ne
    change Disjoint (cell i) (cell j)
    rw [cell_eq p _ (sub hi),cell_eq p _ (sub hj)]
    exact Set.disjoint_left.mpr fun _ a b => ne (Eq.trans (Eq.symm a) b)
  exact (congrArg μ cover).trans (measure_biUnion_finset dis fun _ _ => assignment_measurable _ _)

end

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)


/-- The likelihood comparison uses only the accepted logs of the
completed verifier. Rejected runs and unobserved coordinates have no term. -/
theorem transfer (μ : Measure World) (ρ : ENNReal)
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      ρ * (1 / 2^80) +
      ∑ obs ∈ WhirPreludeCases.logs (verifier l z pow18 d budget fuel attempts mode reg ctx
        left right x y lc rc),
        (μ (cell obs) - ρ * (256 : ENNReal)⁻¹ ^ (footprint (obs.map view)).card) := by
  let p := verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  let event := failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  let ls := (WhirPreludeCases.logs p).filter (fun obs => tape obs ∈ event)
  have det : ∀ w, tape (run p (shared w)).run.2 ∈ event ↔ w ∈ event :=
    fun w => Set.ext_iff.mp (observed_eq l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc) w
  have hit : ∀ w ∈ event, (run p (shared w)).run.1 ≠ none := by
    rintro w ⟨a,t,o,ok,_⟩
    unfold p
    rw [(preserves l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1]
    unfold WhirPointwiseAudit.Accepts at ok
    rw [ok]
    simp
  have ideal : law event ≤ 1 / 2^80 :=
    WhirPointwiseAudit.risk l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      hq hn fl fr
  refine le_trans (b := ρ * law event + ∑ obs ∈ ls, (μ (cell obs) - ρ * law (cell obs))) ?_ ?_
  · rw [sum_mass p μ event det hit,sum_mass p law event det hit,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro obs _
    rw [add_comm]
    exact le_tsub_add
  · apply add_le_add (mul_le_mul_right ideal ρ)
    simp only [cell,assignment_mass]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end

end
end FormalProof4FHE.HasteBoots.WhirAuxFinish
