module
public import FormalProof4FHE.HasteBoots.WhirInputSwitch

@[expose] public section
/-! From the acceptance-based replay pool to a charge computed on
each ordinary selector log. No term is charged for a suspended
selector's final output. A repeated input contributes at most once. -/
namespace FormalProof4FHE.HasteBoots.WhirSwitchWork
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace chosen record)
open WhirLifetimeSearch (output prefixAt path member value)
open WhirReplayPool (pool)
open WhirCompactSelection (charge)
open WhirInputSwitch (alternatives)
open WhirMerkleCache (keys)
open WhirPreludeCases (logs)
open OracleMachine (Command)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → Command S Case) (start : S) (q : ℕ)

def picked (l : Trace) : Finset Case :=
  WhirLifetimeSearch.nominate (fun c => {c}) (chosen (prefixAt step start q) l)

def extra (l : Trace) (x : Input) :=
  alternatives step start q l x \ picked step start q l

def base (l : Trace) := ∑ c ∈ picked step start q l, charge c
def fee (l : Trace) (x : Input) := ∑ c ∈ extra step start q l x, charge c

def bill (l : Trace) :=
  base step start q l + ∑ x ∈ (keys l).toFinset, fee step start q l x

theorem cover (w : World) :
    let l := path (prefixAt step start q) w
    pool step start q w ⊆ picked step start q l ∪
      (keys l).toFinset.biUnion (extra step start q l) := by
  intro l c hc
  by_cases h : c ∈ picked step start q l
  · exact Finset.mem_union_left _ h
  have diff : output step start q w ≠ .inr c := by
    intro eq
    apply h
    unfold picked
    rw [show chosen (prefixAt step start q) l = .inr c from
      (value (prefixAt step start q) w).trans eq]
    exact Finset.mem_singleton_self _
  obtain ⟨x,hx,m⟩ := WhirInputSwitch.locate step start q w c hc diff
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨x,List.mem_toFinset.mpr hx,Finset.mem_sdiff.mpr ⟨m,h⟩⟩)

/-- A case influenced by several inputs may be billed more than once.
The original pool counts the case only once. -/
theorem amount (w : World) :
    (∑ c ∈ pool step start q w, charge c) ≤
      bill step start q (path (prefixAt step start q) w) := by
  let l := path (prefixAt step start q) w
  let a := picked step start q l
  let t := (keys l).toFinset
  let b := extra step start q l
  let u := t.biUnion b
  have dis : Disjoint a u := by
    apply Finset.disjoint_left.mpr
    intro c hc m
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp m
    exact (Finset.mem_sdiff.mp h).2 hc
  refine (Finset.sum_le_sum_of_subset (cover step start q w)).trans ?_
  change (∑ c ∈ a ∪ u, charge c) ≤ (∑ c ∈ a, charge c) + ∑ x ∈ t, ∑ c ∈ b x, charge c
  rw [Finset.sum_union dis]
  apply Nat.add_le_add_left
  have eq (x : Input) (hx : x ∈ t) :
      ∑ c ∈ b x, charge c = ∑ c ∈ u, if c ∈ b x then charge c else 0 := by
    rw [← Finset.sum_filter]
    have same : u.filter (· ∈ b x) = b x := by
      ext c
      exact Finset.mem_filter.trans (and_iff_right_of_imp fun m =>
        Finset.mem_biUnion.mpr ⟨x,hx,m⟩)
    rw [same]
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨x,hx,m⟩ := Finset.mem_biUnion.mp hc
  simpa only [ite_eq_left m] using Finset.single_le_sum
    (f := fun y => if c ∈ b y then charge c else 0) (fun _ _ => Nat.zero_le _) hx

def average :=
  ∑ l ∈ logs (record (prefixAt step start q)), law (WhirAuxFinish.cell l) * bill step start q l

theorem prefix_bound :
    (∫⁻ w, WhirReplayPool.units step start q w ∂law) ≤ average step start q := by
  unfold average
  rw [← WhirLifetimeSearch.expectation (prefixAt step start q) (fun l =>
    (bill step start q l : ENNReal))]
  apply lintegral_mono
  intro w
  unfold WhirReplayPool.units
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (amount step start q w)

theorem lifetime :
    (∫⁻ w, WhirReplayPool.total step start w ∂law) ≤ ⨆ n, average step start n := by
  have mono : Monotone (WhirReplayPool.units step start) := fun _ _ le w =>
    Finset.sum_le_sum_of_subset (WhirReplayPool.increasing step start w le)
  rw [show WhirReplayPool.total step start = fun w => ⨆ n, WhirReplayPool.units step start n w
      from rfl,lintegral_iSup (WhirReplayPool.units_measurable step start) mono]
  exact iSup_mono (prefix_bound step start)

theorem risk (bound : ∀ n, average step start n ≤ 4096) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 :=
  WhirReplayPool.risk step start ((lifetime step start).trans (iSup_le bound))

/-- Distinct inputs with nonempty replies, over all finite prefixes.
Stream slices and hash aliases of the same input count once. -/
def reads (w : World) : ENNReal :=
  ⨆ n, (((keys (path (prefixAt step start n) w)).toFinset.card : ℕ) : ENNReal)

theorem reads_measurable : Measurable (reads step start) :=
  Measurable.iSup fun n => WhirLifetimeSearch.measurable_cost (prefixAt step start n)
    (fun l => ((keys l).toFinset.card : ENNReal))

def Caps (b d : ℕ) :=
  ∀ n, ∀ l ∈ logs (record (prefixAt step start n)),
    base step start n l ≤ b ∧ ∀ x ∈ keys l, fee step start n l x ≤ d

theorem by_inputs {b d : ℕ} (cap : Caps step start b d) :
    (∫⁻ w, WhirReplayPool.total step start w ∂law) ≤
      b + (∫⁻ w, reads step start w ∂law) * d := by
  have bound (w : World) :
      WhirReplayPool.total step start w ≤ (b : ENNReal) + reads step start w * d := by
    refine iSup_le fun n => ?_
    let l := path (prefixAt step start n) w
    obtain ⟨a,f⟩ := cap n l (member _ w)
    have cost : bill step start n l ≤ b + (keys l).toFinset.card * d := by
      have h := Finset.sum_le_sum (s := (keys l).toFinset)
        (fun x m => f x (List.mem_toFinset.mp m))
      rw [Finset.sum_const,smul_eq_mul] at h
      exact Nat.add_le_add a h
    unfold WhirReplayPool.units
    rw [← Nat.cast_sum]
    refine (Nat.cast_le.mpr ((amount step start n w).trans cost)).trans ?_
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add le_rfl (mul_le_mul_left
      (le_iSup (fun j => ((keys (path (prefixAt step start j) w)).toFinset.card : ENNReal)) n) _)
  refine (lintegral_mono bound).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_mul_const _ (reads_measurable step start)]

theorem work {b d : ℕ} (cap : Caps step start b d) :
    law (WhirForcedLifetime.uncertified step start) * 2^92 ≤
      b + (∫⁻ w, reads step start w ∂law) * d := by
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact (measure_mono (WhirForcedLifetime.failure step start)).trans
    ((WhirReplayPool.expected step start).trans (ENNReal.div_le_div_right
      (by_inputs step start cap) _))

theorem calibrated {b d : ℕ} (cap : Caps step start b d)
    (budget : (b : ENNReal) + (∫⁻ w, reads step start w ∂law) * d ≤ 4096) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 :=
  WhirReplayPool.risk step start ((by_inputs step start cap).trans budget)

/-- Bound each input by its number of alternative cases. Only cases
that can actually be returned at some prefix need a charge bound. -/
theorem caps {b d : ℕ}
    (size : ∀ n c, c ∈ WhirReplayPool.options step start n → charge c ≤ b)
    (degree : ∀ n, ∀ l ∈ logs (record (prefixAt step start n)),
      ∀ x ∈ keys l, (extra step start n l x).card ≤ d) :
    Caps step start b (d * b) := by
  intro n l hl
  have bound (s : Finset Case) (sub : s ⊆ WhirReplayPool.options step start n) :
      ∑ c ∈ s, charge c ≤ s.card * b := by
    have h := Finset.sum_le_sum (s := s) (fun c hc => size n c (sub hc))
    rwa [Finset.sum_const,smul_eq_mul] at h
  constructor
  · have sub : picked step start n l ⊆ WhirReplayPool.options step start n :=
      fun _ h => Finset.mem_biUnion.mpr ⟨l,hl,h⟩
    refine (bound _ sub).trans ?_
    unfold picked
    cases chosen (prefixAt step start n) l <;> simp [WhirLifetimeSearch.nominate]
  · intro x hx
    have sub : extra step start n l x ⊆ WhirReplayPool.options step start n :=
      fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    exact (bound _ sub).trans (Nat.mul_le_mul_right _ (degree n l hl x hx))

/-- A cap on the number of switched cases per actual input yields an
expected-input bound. No limit on a single execution's length is needed. -/
theorem compact (pow18 : Bool) (d : ℕ)
    (size : ∀ n c, c ∈ WhirReplayPool.options step start n →
      WhirCompactSelection.small c ∧ c.pow18 = pow18)
    (degree : ∀ n, ∀ l ∈ logs (record (prefixAt step start n)),
      ∀ x ∈ keys l, (extra step start n l x).card ≤ d)
    (budget : (∫⁻ w, reads step start w ∂law) * d ≤ if pow18 then 17 else 10) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 := by
  have prices : ∀ n c, c ∈ WhirReplayPool.options step start n →
      charge c ≤ WhirGuardPrice.units pow18 := by
    intro n c hc
    obtain ⟨sm,mode⟩ := size n c hc
    rw [WhirCompactSelection.charge_small c sm,mode]
  apply calibrated step start (caps step start prices degree)
  rw [Nat.cast_mul,← mul_assoc]
  refine (add_le_add le_rfl (mul_le_mul_left budget _)).trans ?_
  cases pow18 <;> norm_num [WhirGuardPrice.units]

end
end FormalProof4FHE.HasteBoots.WhirSwitchWork
