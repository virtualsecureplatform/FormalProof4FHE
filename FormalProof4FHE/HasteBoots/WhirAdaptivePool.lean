module
public import FormalProof4FHE.HasteBoots.WhirDisclosure
public import FormalProof4FHE.HasteBoots.WhirLifetimeSearch

@[expose] public section
/-! Lifetime selection with a pool chosen on each completed path.
A selector can diverge. No case is charged on suspended paths. -/
namespace FormalProof4FHE.HasteBoots.WhirAdaptivePool
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace record chosen fixed)
open WhirSelectionProfile (View branch oracle mask bits)
open WhirLifetimeSearch (path member on_path prefixAt)
open WhirDisclosure (Pool bad admits branch_bound)
open WhirSharedMachine (shared)
open WhirPreludeCases (logs)
open OracleProgram (run)
open OracleMachine (Command)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → Command S Pool) (start : S) (f : View)

def returns (q : ℕ) (w : World) (p : Pool) (l : Trace) :=
  (run (prefixAt step start q) (shared (oracle f w))).run = (.inr p,l)

def done (q : ℕ) := {w | ∃ p l, returns step start f q w p l}

def failed (q : ℕ) := {w | ∃ p l, returns step start f q w p l ∧ w ∈ bad f l p}

def finished := ⋃ q, done step start f q
def exception := ⋃ q, failed step start f q

theorem stable {i j : ℕ} (le : i ≤ j) {w : World} {p : Pool} {l : Trace}
    (ok : returns step start f i w p l) : returns step start f j w p l := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  exact (OracleMachine.completed_run step i u start _ p (congrArg Prod.fst ok)).trans ok

theorem increasing : Monotone (failed step start f) := by
  rintro i j le w ⟨p,l,h,no⟩
  exact ⟨p,l,stable step start f le h,no⟩

theorem branch_iff (q : ℕ) (l : Trace) (hl : l ∈ logs (record (prefixAt step start q)))
    (w : World) (hw : w ∈ branch f l) (p : Pool) :
    returns step start f q w p l ↔ chosen (prefixAt step start q) l = .inr p := by
  have sel := fixed (prefixAt step start q) l hl (oracle f w) hw
  have eq := (on_path (prefixAt step start q) l hl (oracle f w)).mp hw
  unfold returns
  exact ⟨fun h => sel.symm.trans (congrArg Prod.fst h),fun h => Prod.ext (sel.trans h) eq⟩

def complete (q : ℕ) :=
  (logs (record (prefixAt step start q))).filter fun l =>
    ∃ p, chosen (prefixAt step start q) l = .inr p

theorem recorded {q : ℕ} {w : World} {p : Pool} {l : Trace}
    (ok : returns step start f q w p l) :
    l ∈ complete step start q ∧ w ∈ branch f l := by
  have eq : path (prefixAt step start q) (oracle f w) = l := congrArg Prod.snd ok
  have mem := member (prefixAt step start q) (oracle f w)
  rw [eq] at mem
  have hw : w ∈ branch f l := (on_path _ l mem _).mpr eq
  exact ⟨Finset.mem_filter.mpr ⟨mem,p,(branch_iff step start f q l mem w hw p).mp ok⟩,hw⟩

theorem partition (q : ℕ) :
    law (done step start f q) = ∑ l ∈ complete step start q, law (branch f l) := by
  have eq : done step start f q = ⋃ l ∈ complete step start q, branch f l := by
    ext w
    constructor
    · rintro ⟨p,l,h⟩
      obtain ⟨hl,bl⟩ := recorded step start f h
      exact Set.mem_iUnion₂.mpr ⟨l,hl,bl⟩
    · intro h
      obtain ⟨l,hl,hw⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨mem,p,out⟩ := Finset.mem_filter.mp hl
      exact ⟨p,l,(branch_iff step start f q l mem w hw p).mpr out⟩
  have dis : Set.PairwiseDisjoint ↑(complete step start q) (branch f) := by
    intro l hl r hr ne
    apply Set.disjoint_left.mpr
    intro w a b
    exact ne (((on_path _ l (Finset.mem_filter.mp hl).1 (oracle f w)).mp a).symm.trans
      ((on_path _ r (Finset.mem_filter.mp hr).1 (oracle f w)).mp b))
  rw [eq,measure_biUnion_finset dis (fun l _ => WhirSelectionProfile.measurable f l)]

theorem finite (q : ℕ) :
    law (failed step start f q) ≤ law (done step start f q) * (1 / 2^80) := by
  have sub : failed step start f q ⊆
      ⋃ l ∈ complete step start q, branch f l ∩ failed step start f q := by
    intro w h
    obtain ⟨p,l,ok,no⟩ := h
    obtain ⟨m,hw⟩ := recorded step start f ok
    exact Set.mem_iUnion₂.mpr ⟨l,m,hw,p,l,ok,no⟩
  rw [partition,Finset.sum_mul]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨m,p,out⟩ := Finset.mem_filter.mp hl
  refine le_trans (measure_mono ?_) (branch_bound f l p)
  rintro w ⟨bl,d,r,ok,no⟩
  have eq := (branch_iff step start f q l m w bl p).mpr out
  have same : (Sum.inr d : S ⊕ Pool) = .inr p ∧ r = l := Prod.mk.inj (ok.symm.trans eq)
  obtain ⟨rfl,rfl⟩ := And.intro (Sum.inr.inj same.1) same.2
  exact ⟨bl,no⟩

theorem lifetime :
    law (exception step start f) ≤ law (finished step start f) * (1 / 2^80) := by
  rw [exception,(increasing step start f).measure_iUnion]
  exact iSup_le fun q => (finite step start f q).trans
    (mul_le_mul_left (measure_mono (Set.subset_iUnion _ q)) _)

theorem risk : law (exception step start f) ≤ 1 / 2^80 := by
  refine (lifetime step start f).trans ?_
  exact (mul_le_mul_left (prob_le_one) _).trans (one_mul _).le

/-- One exception set works simultaneously at all stopping times, for
every member of the returned pool and for either witness mode. -/
theorem certified {w : World} (outside : w ∉ exception step start f)
    {q : ℕ} {p : Pool} {l : Trace} (out : returns step start f q w p l)
    {c : Case} (hc : c ∈ p.cases)
    (ok : admits f l c (p.allot c) ((c.withMode true).trace w)) (b : Bool) :
    (c.withMode b).Certified w := by
  by_contra no
  exact outside (Set.mem_iUnion.mpr ⟨q,p,l,out,c,hc,ok,b,no⟩)

def uncertified : Set World :=
  {w | ∃ q p l, returns step start f q w p l ∧ ∃ c ∈ p.cases,
    ∃ b, ¬ (c.withMode b).Certified w}

/-- A tail event for unchanged verification. Only accepted runs with
insufficient allowance contribute. No witness search appears here. -/
def excess : Set World :=
  {w | ∃ q p l, returns step start f q w p l ∧ ∃ c ∈ p.cases,
    (run (c.withMode true).verifier (shared w)).run.1 ≠ none ∧
    ¬ admits f l c (p.allot c) ((c.withMode true).trace w)}

theorem tail :
    law (uncertified step start f) ≤
      law (finished step start f) * (1 / 2^80) + law (excess step start f) := by
  have sub : uncertified step start f ⊆ exception step start f ∪ excess step start f := by
    rintro w ⟨q,p,l,out,c,hc,b,no⟩
    by_cases h : w ∈ exception step start f
    · exact .inl h
    have miss : w ∈ WhirCompactSelection.event c := by
      apply WhirCompactSelection.both c b
      by_contra good
      exact no (Case.valid _ _ good)
    exact .inr ⟨q,p,l,out,c,hc,miss.1,fun ok =>
      no (certified step start f h out hc ok b)⟩
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add (lifetime step start f) le_rfl))

variable (width : Coordinate → ℕ)

/-- Only the overlap with the realized verification trace is needed,
even when the selector reads many unrelated bytes. -/
theorem low {w : World} (outside : w ∉ exception step start (mask width))
    {q : ℕ} {p : Pool} {l : Trace} (out : returns step start (mask width) q w p l)
    {c : Case} (hc : c ∈ p.cases)
    (ok : WhirCompactSelection.charge c * 2^(bits width l ((c.withMode true).trace w)) ≤
      p.allot c) (b : Bool) :
    (c.withMode b).Certified w := by
  by_contra no
  have miss : w ∈ WhirCompactSelection.event c := by
    apply WhirCompactSelection.both c b
    by_contra good
    exact no (Case.valid _ _ good)
  obtain ⟨r,hr,hw⟩ := (c.withMode true).cover w miss
  have compat : WhirSelectionProfile.compatible (mask width) l r := by
    by_contra contra
    have hit : w ∈ WhirAuxFinish.cell r ∩ branch (mask width) l :=
      ⟨hw,(recorded step start _ out).2⟩
    rw [WhirSelectionProfile.incompatible _ _ _ contra] at hit
    exact hit
  apply no
  apply certified step start _ outside out hc _ b
  rw [Case.trace_eq _ r hr w hw] at ok ⊢
  exact WhirDisclosure.low _ _ _ _ _ compat ok

end
end FormalProof4FHE.HasteBoots.WhirAdaptivePool
