module
public import FormalProof4FHE.HasteBoots.WhirForcedLifetime

@[expose] public section
/-! An automatic cover using only replayed selector outputs and
accepting verifier logs. No extraction predicate is needed to define
the pool or its charge. -/
namespace FormalProof4FHE.HasteBoots.WhirReplayPool
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case seen record chosen fixed)
open WhirLifetimeSearch (output prefixAt nominate reachable_iff persists)
open WhirForcedLifetime (active joint missed uncertified)
open WhirCompactSelection (charge)
open WhirSelectionBias (force force_measurable)
open WhirPreludeCases (logs tape)
open WhirLifetimeSearch (path on_path)
open WhirAuxFinish (cell)
open OracleMachine (Command)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → Command S Case) (start : S)

def options (q : ℕ) :=
  WhirAdaptiveSearch.reachable (prefixAt step start q) (nominate fun c => ({c} : Finset Case))

def possible (q : ℕ) (c : Case) :=
  ⋃ r ∈ logs (c.withMode true).verifier, {w | output step start q (force r w) = .inr c}

def pool (q : ℕ) (w : World) :=
  (options step start q).filter fun c => w ∈ possible step start q c

theorem reachable (q : ℕ) (c : Case) :
    c ∈ options step start q ↔ ∃ w, output step start q w = .inr c := by
  rw [options,reachable_iff]
  apply exists_congr
  intro w
  cases output step start q w <;> simp [nominate,eq_comm]

theorem member (q : ℕ) (w : World) (c : Case) :
    c ∈ pool step start q w ↔ ∃ r ∈ logs (c.withMode true).verifier,
      output step start q (force r w) = .inr c := by
  simp only [pool,Finset.mem_filter,possible,Set.mem_iUnion,exists_prop,Set.mem_ofPred_eq]
  refine and_iff_right_of_imp ?_
  rintro ⟨r,_,out⟩
  exact (reachable step start q c).mpr ⟨_,out⟩

theorem increasing (w : World) : Monotone (fun q => pool step start q w) := by
  intro i j h c hc
  obtain ⟨r,m,out⟩ := (member step start i w c).mp hc
  exact (member step start j w c).mpr ⟨r,m,persists step start h _ out⟩

theorem covers (q : ℕ) (w : World) :
    ∀ r ∈ active step start joint q w, ∃ c ∈ pool step start q w, r ∈ joint c := by
  intro r hr
  obtain ⟨c,out,m⟩ := (WhirForcedLifetime.active_iff _ _ _ _ _ _).mp hr
  exact ⟨c,(member step start q w c).mpr ⟨r,(Finset.mem_filter.mp m).1,out⟩,m⟩

theorem measurable (q : ℕ) (c : Case) : MeasurableSet (possible step start q c) := by
  let mark : S ⊕ Case → Finset Trace := fun x => if x = .inr c then {[]} else ∅
  have eq : {v | output step start q v = .inr c} =
      WhirForcedSelection.selected (prefixAt step start q) mark [] := by
    ext v
    change output step start q v = .inr c ↔ [] ∈ mark (output step start q v)
    unfold mark
    split <;> simp_all
  apply MeasurableSet.biUnion (Finset.countable_toSet _)
  intro r _
  change MeasurableSet (force r ⁻¹' {v | output step start q v = .inr c})
  rw [eq]
  exact (WhirForcedSelection.measurable _ _ _).preimage (force_measurable r)

def units (q : ℕ) (w : World) : ENNReal := ∑ c ∈ pool step start q w, (charge c : ENNReal)

def total (w : World) := ⨆ q, units step start q w

theorem expand (q : ℕ) :
    units step start q = fun w => ∑ c ∈ options step start q,
      (possible step start q c).indicator (fun _ => (charge c : ENNReal)) w := by
  funext w
  simp only [units,pool,Finset.sum_filter,Set.indicator]

theorem units_measurable (q : ℕ) : Measurable (units step start q) := by
  rw [expand]
  exact Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator (measurable _ _ _ _)

theorem average :
    (∫⁻ w, total step start w ∂law) =
      ⨆ q, ∑ c ∈ options step start q, (charge c : ENNReal) * law (possible step start q c) := by
  have mono : Monotone (units step start) := fun _ _ le w =>
    Finset.sum_le_sum_of_subset (increasing step start w le)
  rw [show total step start = fun w => ⨆ q, units step start q w from rfl,
    lintegral_iSup (units_measurable step start) mono]
  refine iSup_congr fun q => ?_
  rw [expand,lintegral_finsetSum (f := fun c => (possible step start q c).indicator
    (fun _ => (charge c : ENNReal))) _ (fun c _ =>
      measurable_const.indicator (measurable step start q c))]
  exact Finset.sum_congr rfl fun c _ => lintegral_indicator_const (measurable step start q c) _

theorem expected :
    law (missed step start) ≤ (∫⁻ w, total step start w ∂law) / 2^92 := by
  apply WhirForcedLifetime.expected
  filter_upwards with w
  intro q
  refine ⟨_,covers step start q w,?_⟩
  rw [Nat.cast_sum]
  exact le_iSup (fun j => units step start j w) q

theorem risk (budget : (∫⁻ w, total step start w ∂law) ≤ 4096) :
    law (uncertified step start) ≤ 1 / 2^80 := by
  refine (measure_mono (WhirForcedLifetime.failure step start)).trans
    ((expected step start).trans ((ENNReal.div_le_div_right budget _).trans ?_))
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

/-- A replay can also be checked by matching two ordinary logs. On
shared coordinates the two logs must agree. The remaining selector
coordinates must be present in the background tape. -/
def matchesOn (l r : Trace) (w : World) :=
  (∀ i ∈ seen l ∩ seen r, tape l i = tape r i) ∧
    w ∈ assignment (seen l \ seen r) (tape l)

theorem matched (l r : Trace) (w : World) :
    force r w ∈ cell l ↔ matchesOn l r w := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
      exact (h i a).symm.trans (ite_eq_left b)
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
      exact (show force r w i = w i from ite_eq_right b).symm.trans (h i a)
  · rintro ⟨yes,other⟩ i hi
    by_cases h : i ∈ seen r
    · exact (show force r w i = tape r i from ite_eq_left h).trans
        (yes i (Finset.mem_inter.mpr ⟨hi,h⟩)).symm
    · exact (show force r w i = w i from ite_eq_right h).trans
        (other i (Finset.mem_sdiff.mpr ⟨hi,h⟩))

theorem by_logs (q : ℕ) (w : World) (c : Case) :
    c ∈ pool step start q w ↔
      ∃ l ∈ logs (record (prefixAt step start q)),
        chosen (prefixAt step start q) l = .inr c ∧
        ∃ r ∈ logs (c.withMode true).verifier, matchesOn l r w := by
  rw [member]
  let p := prefixAt step start q
  constructor
  · rintro ⟨r,m,h⟩
    have mem := WhirLifetimeSearch.member p (force r w)
    exact ⟨_,mem,(WhirLifetimeSearch.value p _).trans h,r,m,
      (matched _ _ _).mp ((on_path p _ mem _).mpr rfl)⟩
  · rintro ⟨l,mem,h,r,m,ok⟩
    exact ⟨r,m,(fixed p _ mem _ ((matched l r w).mpr ok)).trans h⟩

/-- Sufficient pathwise test using only accepting logs. The globally
reachable set of cases can be arbitrarily large. -/
theorem guarded (ok : ∀ᵐ w ∂law, ∀ q, WhirCompactSelection.fits (pool step start q w)) :
    law (uncertified step start) ≤ 1 / 2^80 :=
  WhirForcedLifetime.guarded step start
    (ok.mono fun w hw q => ⟨_,covers step start q w,hw q⟩)

/-- Full replies are harmless when forcing a case's own accepting log
cannot make the selector newly return that case. -/
theorem stable (safe : ∀ q w c, ∀ r ∈ logs (c.withMode true).verifier,
    output step start q (force r w) = .inr c → output step start q w = .inr c) :
    law (uncertified step start) ≤ 1 / 2^80 := by
  apply guarded
  filter_upwards with w q
  let s := pool step start q w
  have same (c : Case) (m : c ∈ s) : output step start q w = .inr c := by
    obtain ⟨r,hr,h⟩ := (member step start q w c).mp m
    exact safe q w c r hr h
  have size : s.card ≤ 1 := Finset.card_le_one.mpr fun c hc d hd =>
    Sum.inr.inj ((same c hc).symm.trans (same d hd))
  have each (c : Case) (_ : c ∈ s) : charge c ≤ 4096 := by
    unfold charge WhirGuardPrice.units
    split_ifs <;> decide
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right 4096 size).trans (by decide)

end
end FormalProof4FHE.HasteBoots.WhirReplayPool
