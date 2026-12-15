module
public import FormalProof4FHE.HasteBoots.WhirSearchWork

@[expose] public section
/-! Lifetime search on a shared tape. A suspended prefix contributes
observations but never nominates a candidate. A completed prefix retains
its answer at every larger fuel. -/
namespace FormalProof4FHE.HasteBoots.WhirLifetimeSearch
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace record chosen recorded fixed seen)
open WhirAuxFinish (cell cell_eq)
open WhirPreludeCases (logs tape)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open OracleMachine (Command)
open WhirAdaptiveSearch (Test success charged reachable)
open WhirSearchSurvival (average trials)
open scoped Classical
noncomputable section

variable {A S K : Type}

def path (p : Program A) (w : World) : Trace := (run p (shared w)).run.2

theorem member (p : Program A) (w : World) : path p w ∈ logs (record p) :=
  WhirPreludeCases.realized.mpr ⟨w,_,recorded p w⟩

theorem on_path (p : Program A) (l : Trace) (hl : l ∈ logs (record p)) (w : World) :
    w ∈ cell l ↔ path p w = l := by
  rw [cell_eq _ _ hl]
  change (run (record p) (shared w)).run.2 = l ↔ _
  rw [recorded]
  rfl

theorem value (p : Program A) (w : World) :
    chosen p (path p w) = (run p (shared w)).run.1 :=
  (fixed p _ (member p w) w ((on_path p _ (member p w) w).mpr rfl)).symm

theorem expand (p : Program A) (f : Trace → ENNReal) :
    (fun w => f (path p w)) =
      fun w => ∑ l ∈ logs (record p), (cell l).indicator (fun _ => f l) w := by
  funext w
  rw [Finset.sum_eq_single_of_mem (path p w) (member p w)]
  · exact (Set.indicator_of_mem ((on_path p _ (member p w) w).mpr rfl) (fun _ => f (path p w))).symm
  intro l hl ne
  exact Set.indicator_of_notMem (fun h => ne ((on_path p l hl w).mp h).symm) _

theorem expectation (p : Program A) (f : Trace → ENNReal) :
    (∫⁻ w, f (path p w) ∂law) = ∑ l ∈ logs (record p), law (cell l) * f l := by
  rw [expand,lintegral_finsetSum (f := fun l => (cell l).indicator (fun _ => f l)) _ (fun _ _ =>
    measurable_const.indicator (assignment_measurable _ _))]
  apply Finset.sum_congr rfl
  intro l _
  rw [lintegral_indicator_const (show MeasurableSet (cell l) from assignment_measurable _ _),
    mul_comm]

theorem measurable_cost (p : Program A) (f : Trace → ENNReal) :
    Measurable (fun w => f (path p w)) := by
  rw [expand]
  exact Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator (assignment_measurable _ _)

variable (step : S → Command S A) (start : S) (targets : A → Finset K) (test : K → Test)

def prefixAt (q : ℕ) := OracleMachine.take step q start

def nominate : S ⊕ A → Finset K
  | .inl _ => ∅
  | .inr a => targets a

def output (q : ℕ) (w : World) := (run (prefixAt step start q) (shared w)).run.1

def event (q : ℕ) := success (prefixAt step start q) (nominate targets) test

def eventual := ⋃ q, event step start targets test q

theorem persists {i j : ℕ} (le : i ≤ j) (w : World) {a : A}
    (h : output step start i w = .inr a) : output step start j w = .inr a := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  exact (congrArg Prod.fst (OracleMachine.completed_run step i u start (shared w) a h)).trans h

theorem nominated {i j : ℕ} (le : i ≤ j) (w : World) :
    nominate targets (output step start i w) ⊆ nominate targets (output step start j w) := by
  cases h : output step start i w with
  | inl => exact Finset.empty_subset _
  | inr a => rw [persists step start le w h]

theorem increasing : Monotone (event step start targets test) := by
  rintro i j le w ⟨k,hk,hit⟩
  exact ⟨k,nominated step start targets le w hk,hit⟩

theorem lifetime :
    law (eventual step start targets test) = ⨆ q, law (event step start targets test q) :=
  (increasing step start targets test).measure_iUnion

theorem reachable_iff (q : ℕ) (k : K) :
    k ∈ reachable (prefixAt step start q) (nominate targets) ↔
      ∃ w, k ∈ nominate targets (output step start q w) := by
  constructor
  · intro h
    obtain ⟨l,_,m⟩ := Finset.mem_biUnion.mp h
    exact ⟨tape l,m⟩
  · rintro ⟨w,m⟩
    exact Finset.mem_biUnion.mpr ⟨_,member _ w,by rw [value]; exact m⟩

def counted (q : ℕ) (w : World) :=
  let p := prefixAt step start q
  charged p (nominate targets) test (path p w)

theorem counted_mono (w : World) : Monotone (fun q => counted step start targets test q w) := by
  intro i j le k hk
  obtain ⟨h,m⟩ := Finset.mem_filter.mp hk
  apply Finset.mem_filter.mpr
  constructor
  · obtain ⟨u,hu⟩ := (reachable_iff step start targets i k).mp h
    exact (reachable_iff step start targets j k).mpr ⟨u,nominated step start targets le u hu⟩
  · unfold WhirAdaptiveSearch.relevant at m ⊢
    rw [value] at m ⊢
    rcases m with sel | read
    · exact .inl (nominated step start targets le w sel)
    right
    intro dis
    apply read
    refine Disjoint.mono_left ?_ dis
    intro c hc
    obtain ⟨o,ho,mc⟩ := Finset.mem_biUnion.mp hc
    have sub := (OracleMachine.log_prefix step i j le start (shared w)).sublist.map WhirSharedMachine.view
    exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
      (sub.subset (List.mem_toFinset.mp ho)),mc⟩

def work (w : World) : ENNReal := ⨆ q, ((counted step start targets test q w).card : ENNReal)

theorem mean :
    (∫⁻ w, work step start targets test w ∂law) =
      ⨆ q, average test (prefixAt step start q) (nominate targets) := by
  let cost := fun q w => ((counted step start targets test q w).card : ENNReal)
  have meas (q) : Measurable (cost q) :=
    measurable_cost (prefixAt step start q) (fun l =>
      (trials test (prefixAt step start q) (nominate targets) l : ENNReal))
  have mono : Monotone cost := by
    intro i j le w
    exact Nat.cast_le.mpr (Finset.card_le_card (counted_mono step start targets test w le))
  rw [show work step start targets test = fun w => ⨆ q, cost q w from rfl,
    lintegral_iSup meas mono]
  exact iSup_congr fun q => expectation (prefixAt step start q) (fun l =>
    (trials test (prefixAt step start q) (nominate targets) l : ENNReal))

theorem expected (r : ENNReal) (rate : ∀ k, law (test k).hit ≤ r) :
    law (eventual step start targets test) ≤ (∫⁻ w, work step start targets test w ∂law) * r := by
  rw [lifetime,mean,ENNReal.iSup_mul]
  exact iSup_mono fun q => WhirSearchSurvival.expected test (prefixAt step start q)
    (nominate targets) r rate

def exposure (w : World) :=
  ⨆ q, ∑ k ∈ counted step start targets test q w, law (test k).hit

theorem weighted :
    law (eventual step start targets test) ≤ ∫⁻ w, exposure step start targets test w ∂law := by
  rw [lifetime]
  apply iSup_le
  intro q
  let p := prefixAt step start q
  let f := fun l => ∑ k ∈ charged p (nominate targets) test l, law (test k).hit
  refine (WhirAdaptiveSearch.risk p (nominate targets) test).trans ?_
  rw [← expectation p f]
  exact lintegral_mono fun w => le_iSup
    (fun i => ∑ k ∈ counted step start targets test i w, law (test k).hit) q

theorem geometric (sep : WhirSearchSurvival.Separate test)
    (r : ENNReal) (small : r < 1) (rate : ∀ k, law (test k).hit = r)
    (n : ℕ) (cap : ∀ w, work step start targets test w ≤ n) :
    law (eventual step start targets test) ≤ 1 - (1 - r)^n := by
  rw [lifetime]
  apply iSup_le
  intro q
  apply WhirSearchSurvival.bound test (prefixAt step start q) (nominate targets)
    sep _ (ne_of_gt (tsub_pos_of_lt small)) tsub_le_self
  · intro k
    rw [prob_compl_eq_one_sub (WhirSearchSurvival.measurable _),rate]
  intro l hl
  obtain ⟨w,a,h⟩ := WhirPreludeCases.realized.mp hl
  rw [recorded] at h
  have eq : path (prefixAt step start q) w = l := congrArg Prod.snd h
  rw [← eq]
  exact Nat.cast_le (α := ENNReal) |>.mp
    ((le_iSup (fun i => ((counted step start targets test i w).card : ENNReal)) q).trans (cap w))

theorem eventual_iff (w : World) :
    w ∈ eventual step start targets test ↔
      ∃ q a, output step start q w = .inr a ∧ ∃ k ∈ targets a, w ∈ (test k).hit := by
  constructor
  · intro h
    obtain ⟨q,k,m,hit⟩ := Set.mem_iUnion.mp h
    change k ∈ nominate targets (output step start q w) at m
    cases eq : output step start q w with
    | inl => simp [eq,nominate] at m
    | inr a =>
      rw [eq] at m
      exact ⟨q,a,eq,k,m,hit⟩
  · rintro ⟨q,a,h,k,m,hit⟩
    apply Set.mem_iUnion.mpr
    refine ⟨q,k,?_,hit⟩
    change k ∈ nominate targets (output step start q w)
    rw [h]
    exact m

end
end FormalProof4FHE.HasteBoots.WhirLifetimeSearch
