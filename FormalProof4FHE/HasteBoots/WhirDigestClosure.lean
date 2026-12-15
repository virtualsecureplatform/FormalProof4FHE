module
public import FormalProof4FHE.HasteBoots.WhirAuxFinish

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDigestClosure
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirSharedMachine (history shared view seen)
open WhirMerkleCache (keys mem_keys past)
open WhirDigestFinish (entry missing fetch fetch_eq)
open WhirLoggedColumns (relevant)
open WhirScopedReplay (finished)
open WhirPreludeCases (tape)
open WhirLookupRegistration (monitor monitored)
open OracleProgram (Program run)
open scoped Classical


variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

/-- A key with some missing digest bytes, outside the column completion. -/
def gap (w : World) (x : Input) :=
  ¬ relevant x ∧ ∃ i < 64, .inl (x,i) ∉ footprint ((history step q start w).2.map view)

def extra (w : World) :=
  (keys (history step q start w).2).dedup.filter (fun x => decide (gap step start q w x))

theorem distinct (w : World) : (extra step start q w).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

theorem joint_count (w : World) :
    (missing (history step q start w).2).length + (extra step start q w).length ≤
      (history step q start w).2.length := by
  unfold missing extra
  refine (WhirAuxFinish.split_count _ _ _ ?_).trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _))
  intro x h k
  exact (of_decide_eq_true k).1 (of_decide_eq_true h).1

theorem schedule (u v : World) (h : Agrees v (finished step start q u)) :
    extra step start q v = extra step start q u := by
  rw [finished,List.map_append,agrees_append] at h
  have hist := WhirScopedReplay.prefixes step start q h.1
  unfold extra gap
  rw [hist q le_rfl]

def augmented (w : World) :=
  finished step start q w ++ (extra step start q w).map (fun x => view (entry w x))

theorem cover (w : World) :
    footprint (WhirPacketMass.logOf step start q w) ⊆ footprint (augmented step start q w) := by
  intro c m
  obtain ⟨o,ho,hc⟩ := Finset.mem_biUnion.mp m
  rcases List.mem_append.mp (List.mem_toFinset.mp ho) with actual | appended
  · refine Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr (List.mem_append_left _ ?_),hc⟩
    rw [finished,List.map_append]
    exact List.mem_append_left _ actual
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp appended
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  have small : i < 64 := by simpa [bytes] using hi
  simp only [Nat.zero_add]
  have old : footprint (finished step start q w) ⊆ footprint (augmented step start q w) := by
    intro d hd
    obtain ⟨e,he,hit⟩ := Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp he)),hit⟩
  by_cases rel : relevant x
  · exact old (WhirScopedReplay.fetched step start q w x ((mem_keys _ _).mp mem) rel i small)
  by_cases actual : .inl (x,i) ∈ footprint ((history step q start w).2.map view)
  · apply old
    obtain ⟨e,he,hit⟩ := Finset.mem_biUnion.mp actual
    rw [finished,List.map_append]
    exact Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp he)),hit⟩
  have key : x ∈ extra step start q w := List.mem_filter.mpr
    ⟨List.mem_dedup.mpr mem,decide_eq_true ⟨rel,i,small,actual⟩⟩
  refine Finset.mem_biUnion.mpr ⟨view (entry w x),List.mem_toFinset.mpr
    (List.mem_append_right _ (List.mem_map.mpr ⟨x,key,rfl⟩)),?_⟩
  exact Finset.mem_image.mpr ⟨i,by simpa [bytes] using small,by simp⟩

theorem necessary (w : World) (xs : List Input)
    (covers : footprint (WhirPacketMass.logOf step start q w) ⊆
      footprint (finished step start q w ++ xs.map (fun x => view (entry w x)))) :
    extra step start q w ⊆ xs := by
  intro x hx
  obtain ⟨mem,h⟩ := List.mem_filter.mp hx
  obtain ⟨no,i,small,absent⟩ := of_decide_eq_true h
  have m : .inl (x,i) ∈ footprint (finished step start q w ++ xs.map (fun x => view (entry w x))) := by
    apply covers
    refine Finset.mem_biUnion.mpr ⟨WhirMerkleCache.reveal w x,List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_dedup.mp mem,rfl⟩)),?_⟩
    exact Finset.mem_image.mpr ⟨i,by simpa [bytes] using small,by simp⟩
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
    (covers : footprint (WhirPacketMass.logOf step start q w) ⊆
      footprint (finished step start q w ++ xs.map (fun x => view (entry w x)))) :
    (extra step start q w).length ≤ xs.length :=
  (List.subperm_of_subset (distinct step start q w)
    (necessary step start q w xs covers)).length_le

variable {A : Type} (p : Program (Option A))

/-- Observe the existing verifier, then issue the missing cache
hash requests only for an accepted result. No reply changes that result. -/
def complete : Program (Option A) :=
  OracleProgram.bind (monitor p (fun obs res => (res,obs))) fun h =>
    if h.1.isSome then
      OracleProgram.bind (fetch (extra step start q (tape h.2)) (fun _ => none))
        fun _ => .pure h.1
    else .pure h.1

variable (logs : ∀ w, (run p (shared w)).run.2.map view = finished step start q w)

include logs in
theorem exact_run (w : World) :
    let r := (run p (shared w)).run
    (run (complete step start q p) (shared w)).run =
      (r.1,r.2 ++ (if r.1.isSome then extra step start q w else []).map (entry w)) := by
  intro r
  have ok := WhirScalarEvidence.mapped _ (WhirPreludeCases.truthful ((OracleProgram.run_replay p).truthful (shared w)))
  rw [logs w] at ok
  have eq := schedule step start q w _ ok
  rw [complete,OracleProgram.run_bind,ObservationReplay.run_bind,monitored]
  dsimp only [r]
  split
  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,fetch_eq,eq,
      show ∀ a : Option A, (run (.pure a) (shared w)).run = (a,[]) from fun _ => rfl,List.append_nil]
  · simp only [List.map_nil,List.append_nil,
      show ∀ a : Option A, (run (.pure a) (shared w)).run = (a,[]) from fun _ => rfl]

include logs in
theorem calls (w : World) :
    (run (complete step start q p) (shared w)).run.2.length ≤ 2*q := by
  have len := congrArg List.length (logs w)
  simp only [finished,List.length_map,List.length_append] at len
  have joint := joint_count step start q w
  have cap : (history step q start w).2.length ≤ q :=
    OracleMachineExposure.log_length_le step q start (shared w)
  rw [exact_run step start q p logs]
  simp only [List.length_append,List.length_map]
  split
  · omega
  · rw [List.length_nil]; omega

include logs in
theorem accepted (w : World) (yes : (run p (shared w)).run.1 ≠ none) :
    (run (complete step start q p) (shared w)).run.2.map view =
      augmented step start q w := by
  have some := Option.isSome_iff_ne_none.mpr yes
  rw [exact_run step start q p logs]
  simp only [some,↓reduceIte,List.map_append,logs,List.map_map,Function.comp_def,augmented]

include logs in
theorem restored (w : World) (yes : (run p (shared w)).run.1 ≠ none) :
    (past step start q (tape (run (complete step start q p) (shared w)).run.2)).run =
    (past step start q w).run := by
  have eq := WhirPreludeCases.filled (WhirScalarEvidence.mapped _
    ((OracleProgram.run_replay (complete step start q p)).truthful (shared w)))
  rw [accepted step start q p logs w yes] at eq
  exact replay_of_same (WhirMerkleCache.replay step start q) w _
    (fun c m => eq c (cover step start q w m))

end
end FormalProof4FHE.HasteBoots.WhirDigestClosure
