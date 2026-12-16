module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryRule

@[expose] public section
/-! Compare the fixed verification algorithm to the earlier selector on
every response function, including preflight rejection and failed draws. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRuleRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestPhaseReplay (exec Records)
open WhirHonestQueryState (collectState decode preflight static_guard exact_state claim)
open WhirHonestQuerySelector (program)
open WhirHonestSelectedVerifier (incorrect check audit wrong)
open WhirHonestQueryRule (verifier checked erase)
open WhirHonestAdaptivePlan (value cost result)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open OracleProgram (Program)
noncomputable section

private theorem reject (f : Fixed) (w : World) (bad : preflight (compiled f) ≠ true) :
    value (check f) w = none := by
  unfold preflight at bad
  unfold check WhirStatement.verifier
  rw [ite_eq_right bad]
  rfl

private theorem iff_wrong (pick : Program Fixed) (u : Fixed) (w : World)
    (same : (value pick w).claim = u.claim) :
    w ∈ wrong pick ↔ incorrect u ∧ erase (value (audit pick) w) ≠ none := by
  let f := value pick w
  change (incorrect f ∧ value (WhirStatement.verifier (compiled f)) w ≠ none) ↔ _
  have eq : incorrect f ↔ incorrect u := by
    unfold incorrect f
    rw [same]
  rw [eq,audit,result]
  unfold check value erase
  rw [WhirLookupRegistration.monitored]
  simp [f,value]

private theorem recover {A : Type} (p : Program Fixed) (r : Program A) (d : A → Fixed)
    (h : Records p r d) (w : World) : value p w = d (value r w) := by
  have eq := congrArg Prod.fst (h w)
  exact eq

private theorem project (p : Program (Option Unit)) (q : Program (Option Fixed)) (w : World)
    (h : exec p w = (erase (exec q w).1,(exec q w).2)) :
    value p w = erase (value q w) ∧ cost p w = cost q w := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  exact ⟨a,congrArg List.length b⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def violation : Set World := {w | incorrect u ∧ value (verifier u recipes space aux l fields) w ≠ none}

private theorem decoded (w : World) :
    value (program aux l u recipes space fields) w =
      decode u recipes space fields (value (collectState u recipes space aux l fields) w) :=
  recover (program aux l u recipes space fields) (collectState u recipes space aux l fields)
    (decode u recipes space fields) (exact_state u recipes space aux l fields) w

private theorem passed (w : World) (ok : preflight u.base = true) :
    value (verifier u recipes space aux l fields) w =
      erase (value (audit (program aux l u recipes space fields)) w) ∧
    cost (verifier u recipes space aux l fields) w =
      cost (audit (program aux l u recipes space fields)) w :=
  project (verifier u recipes space aux l fields) (audit (program aux l u recipes space fields)) w
    (checked u recipes space aux l fields w ok)

theorem decision (w : World) :
    value (verifier u recipes space aux l fields) w =
      erase (value (audit (program aux l u recipes space fields)) w) := by
  by_cases ok : preflight u.base = true
  · exact (passed u recipes space aux l fields w ok).1
  rw [verifier,ite_eq_right ok,audit,result,decoded]
  let t := value (collectState u recipes space aux l fields) w
  have no : preflight (compiled (decode u recipes space fields t)) ≠ true :=
    fun h => ok ((static_guard u (WhirHonestQueryPhases.read u recipes space fields t.1) t.2).symm.trans h)
  rw [reject _ w no]
  rfl

theorem same : violation u recipes space aux l fields = wrong (program aux l u recipes space fields) := by
  ext w
  have eq : (value (program aux l u recipes space fields) w).claim = u.claim := by
    rw [decoded,claim]
  change incorrect u ∧ value (verifier u recipes space aux l fields) w ≠ none ↔ _
  rw [decision,iff_wrong _ u w eq]

theorem calls (first : FirstOnly l) (w : World) :
    cost (verifier u recipes space aux l fields) w ≤
      commands l u + budget l + 2 * u.base.budget := by
  by_cases ok : preflight u.base = true
  · rw [(passed u recipes space aux l fields w ok).2]
    exact (WhirHonestQueryRisk.total aux l u recipes space fields first w)
  rw [verifier,ite_eq_right ok]
  exact Nat.zero_le _

open WhirHonestQueryState (State)
open WhirPbsAssignment (request)

def slice (t : State) : Set World := {w |
  value (collectState u recipes space aux l fields) w = t ∧
  w ∈ violation u recipes space aux l fields}

private theorem restrict (p : Program Fixed) (r : Program State) (d : State → Fixed)
    (e : Set World) (eq : e = wrong p) (read : ∀ w, value p w = d (value r w)) (t : State) :
    law {w | value r w = t ∧ w ∈ e} ≤ 1 / 2^80 := by
  refine (measure_mono ?_).trans (WhirPbsCase.risk (request (assignment (d t))))
  rintro w ⟨hit,bad⟩
  rw [eq] at bad
  change w ∈ WhirPbsCase.wrong (request (assignment (value p w))) at bad
  rw [read,hit] at bad
  exact bad

theorem fixed_state (t : State) :
    law (slice u recipes space aux l fields t) ≤ 1 / 2^80 := by
  unfold slice
  exact restrict (program aux l u recipes space fields) (collectState u recipes space aux l fields)
    (decode u recipes space fields) (violation u recipes space aux l fields)
    (same u recipes space aux l fields) (decoded u recipes space aux l fields) t

theorem shortlist (ts : Finset State) :
    law {w | value (collectState u recipes space aux l fields) w ∈ ts ∧
      w ∈ violation u recipes space aux l fields} ≤ (ts.card : ENNReal) * (1 / 2^80) := by
  have h := measure_biUnion_finset_le (μ := law) ts (slice u recipes space aux l fields)
  refine (measure_mono ?_).trans (h.trans ?_)
  · rintro w ⟨mem,bad⟩
    exact Set.mem_iUnion₂.mpr ⟨_,mem,rfl,bad⟩
  · simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := ts) (fun t _ => fixed_state u recipes space aux l fields t)

end
end FormalProof4FHE.HasteBoots.WhirHonestRuleRisk
