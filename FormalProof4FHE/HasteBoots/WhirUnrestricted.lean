module
public import FormalProof4FHE.HasteBoots.WhirSelectionBias

@[expose] public section
/-! Exact risk for unrestricted finite oracle selectors. Testing a
recovery predicate can require classical choice. The search programs
below model information access and make no efficiency claim. -/
namespace FormalProof4FHE.HasteBoots.WhirUnrestricted
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Case Trace failure)
open WhirSharedMachine (shared)
open WhirAuxFinish (cell)
open OracleProgram (Program run)
open WhirLookupRegistration (monitor monitored)
open scoped Classical
noncomputable section

def legal (s : Set Case) (p : Program Case) :=
  ∀ w : World, (run p (shared w)).run.1 ∈ s

def worst (s : Set Case) := ⋃ c ∈ s, c.missed

theorem upper {s : Set Case} {p : Program Case} (ok : legal s p) :
    failure p ⊆ worst s := fun w h => Set.mem_iUnion₂.mpr ⟨_,ok w,h⟩

/-- A miss can be recognized from the run's own observations and output. -/
def probe (c : Case) : Program Bool :=
  monitor c.verifier fun l a => decide (a ≠ none ∧ c.missing l)

theorem tested (c : Case) (w : World) :
    (run (probe c) (shared w)).run.1 = true ↔ w ∈ c.missed := by
  rw [probe,monitored]
  exact decide_eq_true_iff

/-- Stop on the first miss. The fallback is itself a possible output. -/
def search (fallback : Case) : List Case → Program Case
  | [] => .pure fallback
  | c :: cs => OracleProgram.bind (probe c) fun b =>
      if b then .pure c else search fallback cs

theorem step (c fallback : Case) (cs : List Case) (w : World) :
    (run (search fallback (c :: cs)) (shared w)).run.1 =
      if w ∈ c.missed then c else (run (search fallback cs) (shared w)).run.1 := by
  rw [search,OracleProgram.run_bind,ObservationReplay.run_bind]
  simp only [tested]
  split <;> rfl

/-- Count the selector's observations separately from subsequent verification. -/
theorem calls (f : Case) (cs : List Case) (w : World) :
    (run (search f cs) (shared w)).run.2.length ≤ cs.length * 2^47 := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    rw [search,OracleProgram.run_bind,ObservationReplay.run_bind,List.length_cons,
      Nat.add_mul,one_mul,add_comm]
    simp only [List.length_append]
    apply Nat.add_le_add
    · rw [probe,monitored]
      exact (c.mode_result c.joint w).2
    · split
      · exact Nat.zero_le _
      · exact ih

theorem allowed {s : Set Case} (f : Case) (hf : f ∈ s) (cs : List Case)
    (inside : ∀ c ∈ cs, c ∈ s) : legal s (search f cs) := by
  intro w
  induction cs with
  | nil => exact hf
  | cons c cs ih =>
    rw [step]
    split
    · exact inside c (by simp)
    · exact ih fun d hd => inside d (List.mem_cons_of_mem _ hd)

theorem found (f : Case) (cs : List Case) (w : World) :
    w ∈ failure (search f cs) ↔ w ∈ f.missed ∨ ∃ c ∈ cs, w ∈ c.missed := by
  unfold WhirLogSelection.failure
  simp only [Set.mem_ofPred_eq]
  induction cs with
  | nil => simp only [List.not_mem_nil,false_and,exists_false,or_false]; rfl
  | cons c cs ih =>
    rw [step]
    by_cases h : w ∈ c.missed
    · rw [ite_eq_left h]
      exact iff_of_true h (.inr ⟨c,by simp,h⟩)
    · rw [ite_eq_right h,ih]
      simp [h]

theorem attained {s : Set Case} (hs : s.Finite) (ne : s.Nonempty) :
    ∃ p, legal s p ∧ failure p = worst s := by
  obtain ⟨f,hf⟩ := ne
  have ok := allowed f hf hs.toFinset.toList (by simp)
  refine ⟨_,ok,Set.Subset.antisymm (upper ok) ?_⟩
  intro w h
  obtain ⟨c,hc,hw⟩ := Set.mem_iUnion₂.mp h
  exact (found _ _ _).mpr (.inr ⟨c,by simpa using hc,hw⟩)

private def code : Observation → ℕ × Input × ℕ × Input
  | .start x => (0,x,0,[])
  | .output x i y => (1,x,i,y)
  | .hash x y => (2,x,0,y)

local instance : Countable Observation :=
  Function.Injective.countable (f := code) (by intro x y; cases x <;> cases y <;> simp [code])

/-- Cases may contain functions, but their finite failure logs form
a countable index for the union. -/
def Logs (s : Set Case) := {r : Trace // ∃ c ∈ s, r ∈ c.residual}

instance (s : Set Case) : Countable (Logs s) := by unfold Logs; infer_instance

def events (s : Set Case) (t : Finset (Logs s)) := ⋃ r ∈ t, cell r.val

theorem exhaustive (s : Set Case) : worst s = ⋃ t, events s t := by
  ext w
  constructor
  · intro h
    obtain ⟨c,hc,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨r,hr,hit⟩ := c.cover w hw
    let a : Logs s := ⟨r,c,hc,hr⟩
    exact Set.mem_iUnion.mpr ⟨{a},Set.mem_iUnion₂.mpr ⟨a,by simp,hit⟩⟩
  · intro h
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
    obtain ⟨r,_,hit⟩ := Set.mem_iUnion₂.mp ht
    obtain ⟨c,hc,hr⟩ := r.property
    exact Set.mem_iUnion₂.mpr ⟨c,hc,(WhirSelectionBias.covered_iff c w).mpr ⟨_,hr,hit⟩⟩

theorem measurable (s : Set Case) : MeasurableSet (worst s) := by
  rw [exhaustive]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.biUnion (Finset.countable_toSet _)
    fun _ _ => assignment_measurable _ _

theorem finite_cover {s : Set Case} (ne : s.Nonempty) (t : Finset (Logs s)) :
    ∃ p, legal s p ∧ events s t ⊆ failure p ∧
      ∀ w : World, (run p (shared w)).run.2.length ≤ t.card * 2^47 := by
  choose rep mem contains using fun r : Logs s => r.property
  obtain ⟨f,hf⟩ := ne
  refine ⟨_,allowed f hf (t.toList.map rep) ?_,?_,?_⟩
  · intro c hc
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    exact mem r
  · intro w h
    obtain ⟨r,hr,hit⟩ := Set.mem_iUnion₂.mp h
    exact (found _ _ _).mpr (.inr ⟨rep r,List.mem_map.mpr ⟨r,by simpa using hr,rfl⟩,
      (WhirSelectionBias.covered_iff _ _).mpr ⟨_,contains r,hit⟩⟩)
  · intro w
    simpa using calls f (t.toList.map rep) w

theorem finite_sup (s : Set Case) (μ : Measure World) :
    μ (worst s) = ⨆ t, μ (events s t) := by
  have mono : Monotone (events s) := by
    intro t u h w hw
    obtain ⟨r,hr,hit⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨r,h hr,hit⟩
  rw [exhaustive,mono.measure_iUnion]

/-- No hypothesis on the number of inputs, the distribution or the
selector's query budget. Countability is derived from observations. -/
theorem sharp (s : Set Case) (μ : Measure World) :
    μ (worst s) = ⨆ p, ⨆ _ : legal s p, μ (failure p) := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun h => measure_mono (upper h))
  rcases s.eq_empty_or_nonempty with h|ne
  · simp [h,worst]
  rw [finite_sup]
  refine iSup_le fun t => ?_
  obtain ⟨p,hp,sub,_⟩ := finite_cover ne t
  exact (measure_mono sub).trans (le_iSup_of_le p (le_iSup_of_le hp le_rfl))

theorem criterion (s : Set Case) (μ : Measure World) (ε : ENNReal) :
    (∀ p, legal s p → μ (failure p) ≤ ε) ↔ μ (worst s) ≤ ε := by
  rw [sharp]
  simp only [iSup_le_iff]

/-- A failed uniform bound already fails for a single finite selector. -/
theorem witness {s : Set Case} {μ : Measure World} {ε : ENNReal}
    (h : ε < μ (worst s)) : ∃ p, legal s p ∧ ε < μ (failure p) := by
  rw [sharp] at h
  simpa only [lt_iSup_iff,exists_prop] using h

/-- Even a choice with access to the entire oracle cannot do better
in outer measure than the supremum over finite selectors. -/
theorem unrestricted (s : Set Case) (μ : Measure World) (ε : ENNReal) :
    (∀ p, legal s p → μ (failure p) ≤ ε) ↔
      ∀ f : World → Case, (∀ w, f w ∈ s) → μ {w | w ∈ (f w).missed} ≤ ε := by
  constructor
  · intro h f hf
    refine le_trans (measure_mono ?_) ((criterion s μ ε).mp h)
    exact fun w hw => Set.mem_iUnion₂.mpr ⟨_,hf w,hw⟩
  · intro h p hp
    exact h (fun w => (run p (shared w)).run.1) hp

end
end FormalProof4FHE.HasteBoots.WhirUnrestricted
