module
public import FormalProof4FHE.HasteBoots.WhirReadExpectation

@[expose] public section
/-! Bill reachable cases once per path, even if several inputs
can affect the same case or the selector returns that case. -/
namespace FormalProof4FHE.HasteBoots.WhirCaseUnion
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace record)
open WhirLifetimeSearch (path prefixAt expectation output)
open WhirMerkleCache (keys)
open WhirPreludeCases (logs)
open WhirSwitchWork (picked extra)
open WhirReplayPool (pool options units total)
open WhirInputIncidence (uses peak)
open WhirCompactSelection (charge)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S) (q : ℕ)

def candidates (l : Trace) :=
  picked step start q l ∪ (keys l).toFinset.biUnion (extra step start q l)

def cost (l : Trace) := ∑ c ∈ candidates step start q l, charge c

def average :=
  ∑ l ∈ logs (record (prefixAt step start q)),
    law (WhirAuxFinish.cell l) * cost step start q l

theorem prefix_bound :
    (∫⁻ w, units step start q w ∂law) ≤ average step start q := by
  unfold average
  rw [← expectation (prefixAt step start q) (fun l => (cost step start q l : ENNReal))]
  apply lintegral_mono
  intro w
  unfold units
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (WhirSwitchWork.cover step start q w))

private theorem union_bound (t : Finset Input) (f : Input → Finset Case) :
    ∑ c ∈ t.biUnion f, charge c ≤ ∑ x ∈ t, ∑ c ∈ f x, charge c := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t h ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert h]
    refine (Nat.le_add_right _ (∑ c ∈ f x ∩ t.biUnion f, charge c)).trans ?_
    rw [Finset.sum_union_inter]
    exact Nat.add_le_add_left ih _

theorem no_increase (l : Trace) :
    cost step start q l ≤ WhirSwitchWork.bill step start q l := by
  let a := picked step start q l
  let t := (keys l).toFinset
  let f := extra step start q l
  unfold cost candidates WhirSwitchWork.bill
  refine (Nat.le_add_right _ (∑ c ∈ a ∩ t.biUnion f, charge c)).trans ?_
  change (∑ c ∈ a ∪ t.biUnion f, charge c) + _ ≤ _
  rw [Finset.sum_union_inter]
  exact Nat.add_le_add_left (union_bound t f) _

def incident (s : Finset Case) (l : Trace) :=
  (keys l).toFinset.biUnion fun x => s.filter (uses x)

theorem covered (s : Finset Case) (sub : options step start q ⊆ s) (l : Trace)
    (hit : picked step start q l ⊆ incident s l) :
    cost step start q l ≤ (keys l).toFinset.card * peak charge s := by
  have inc : candidates step start q l ⊆ incident s l := by
    intro c m
    rcases Finset.mem_union.mp m with p|alt
    · exact hit p
    obtain ⟨x,hx,e⟩ := Finset.mem_biUnion.mp alt
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr
      ⟨sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp e).1).1,
        WhirInputIncidence.used (WhirInputDegree.necessary step start e)⟩⟩
  refine (Finset.sum_le_sum_of_subset inc).trans ((union_bound _ _).trans ?_)
  have cap := (WhirInputIncidence.finite charge (peak charge s) s).mpr le_rfl
  have bound (x : Input) : ∑ c ∈ s.filter (uses x), charge c ≤ peak charge s :=
    cap _ (Finset.filter_subset _ _) x fun _ m => (Finset.mem_filter.mp m).2
  simpa only [Finset.sum_const,smul_eq_mul] using
    Finset.sum_le_sum (s := (keys l).toFinset) (fun x _ => bound x)

theorem lifetime :
    (∫⁻ w, total step start w ∂law) ≤ ⨆ n, average step start n := by
  have mono : Monotone (units step start) := fun _ _ le w =>
    Finset.sum_le_sum_of_subset (WhirReplayPool.increasing step start w le)
  unfold total
  rw [lintegral_iSup (WhirReplayPool.units_measurable step start) mono]
  exact iSup_mono (prefix_bound step start)

theorem risk (budget : ∀ n, average step start n ≤ 4096) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 :=
  WhirReplayPool.risk step start ((lifetime step start).trans (iSup_le budget))

theorem finite_risk (done : ∀ w, ∃ c, output step start q w = .inr c)
    (budget : average step start q ≤ 4096) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 := by
  apply WhirReplayPool.risk
  refine (lintegral_mono ?_).trans ((prefix_bound step start q).trans budget)
  intro w
  refine iSup_le fun n => Finset.sum_le_sum_of_subset ?_
  rcases le_total n q with le|le
  · exact WhirReplayPool.increasing step start w le
  intro c m
  obtain ⟨r,hr,h⟩ := (WhirReplayPool.member step start n w c).mp m
  obtain ⟨a,ha⟩ := done (WhirSelectionBias.force r w)
  exact (WhirReplayPool.member step start q w c).mpr
    ⟨r,hr,ha.trans ((WhirLifetimeSearch.persists step start le _ ha).symm.trans h)⟩

/-- A selector that has already read an input used by an accepting log
of its answer needs no separate output allowance. -/
theorem read_bound (s : Finset Case) (sub : options step start q ⊆ s)
    (hit : ∀ l ∈ logs (record (prefixAt step start q)),
      picked step start q l ⊆ incident s l) :
    average step start q ≤ WhirReadExpectation.average step start q * peak charge s := by
  unfold average WhirReadExpectation.average
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_right (Nat.cast_le.mpr (covered step start q s sub l (hit l hl))) _

theorem read_risk (s : Finset Case) (ok : WhirInputDegree.within step start ↑s)
    (hit : ∀ n, ∀ l ∈ logs (record (prefixAt step start n)),
      picked step start n l ⊆ incident s l)
    (budget : (∫⁻ w, WhirSwitchWork.reads step start w ∂law) * peak charge s ≤ 4096) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 := by
  rw [WhirReadExpectation.exact_reads] at budget
  apply risk step start
  intro n
  exact (read_bound step start n s (fun c m => ok n c m) (hit n)).trans
    ((mul_le_mul_left (le_iSup (WhirReadExpectation.average step start) n) _).trans budget)

end
end FormalProof4FHE.HasteBoots.WhirCaseUnion
