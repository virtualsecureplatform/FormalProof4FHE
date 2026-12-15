module
public import FormalProof4FHE.HasteBoots.WhirJointWitness

@[expose] public section
/-! A selector may query the same oracle before choosing the entire
guarded instance. The cost of reusing responses depends on distinct
shared coordinates, including aliases between hash and byte reads. -/
namespace FormalProof4FHE.HasteBoots.WhirLogSelection
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirSharedMachine (shared view)
open WhirAuxFinish (cell cell_eq)
open WhirPreludeCases (logs tape)
open OracleProgram (run)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

abbrev Trace := List Observation

def seen (l : Trace) := footprint (l.map view)
def overlap (l r : Trace) := (seen l ∩ seen r).card

/-- A pair of traces with conflicting answers has zero joint mass. -/
theorem joint (l r : Trace) :
    law (cell l ∩ cell r) =
      if (cell l ∩ cell r).Nonempty then
        (256 : ENNReal)⁻¹ ^ (seen l ∪ seen r).card else 0 := by
  split
  next h =>
    obtain ⟨w,hl,hr⟩ := h
    have eq : cell l ∩ cell r = assignment (seen l ∪ seen r) w := by
      ext v
      constructor
      · rintro ⟨left,right⟩ c hc
        rcases Finset.mem_union.mp hc with a|a
        · exact (left c a).trans (hl c a).symm
        · exact (right c a).trans (hr c a).symm
      · intro ok
        exact ⟨fun c hc => (ok c (Finset.mem_union_left _ hc)).trans (hl c hc),
          fun c hc => (ok c (Finset.mem_union_right _ hc)).trans (hr c hc)⟩
    rw [eq,assignment_mass]
  next h => rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]

theorem reuse (l r : Trace) (k : ℕ)
    (limit : (cell l ∩ cell r).Nonempty → overlap l r ≤ k) :
    law (cell l ∩ cell r) ≤ law (cell l) * (256 : ENNReal)^k * law (cell r) := by
  rw [joint]
  split
  next h =>
    refine le_trans (b := law (cell l) * (256 : ENNReal)^(overlap l r) * law (cell r)) ?_
      (mul_le_mul_left (mul_le_mul_right (pow_le_pow_right₀ (by norm_num) (limit h)) _) _)
    have size : (seen l ∪ seen r).card + overlap l r = (seen l).card + (seen r).card :=
      Finset.card_union_add_card_inter _ _
    rw [mul_right_comm,cell,cell,assignment_mass,assignment_mass,← pow_add]
    change _ ≤ (256 : ENNReal)⁻¹ ^ ((seen l).card + (seen r).card) * _
    rw [← size,pow_add,mul_assoc,← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),
      one_pow,mul_one]
  · exact bot_le

/-- Results can have different circuit sizes, stage books and query
budgets. No finite enumeration of possible instances is required. -/
structure Case where
  pl : ℕ
  pk : ℕ
  rl : ℕ
  rr : ℕ
  l : WhirStageReader.Spec pl rl
  z : WhirStageReader.Spec pk rr
  pow18 : Bool
  d : Digest
  k : ℕ
  nz : NeZero k
  budget : ℕ
  fuel : ℕ
  attempts : ℕ
  br : WhirLookupRegistration.Setup
  ks : WhirLookupRegistration.Setup
  index : ℕ
  mode : WhirLookupRegistration.Prelude br ks index k
  n : ℕ
  m : ℕ
  reg : WhirRootRegistration.Registry l z br ks n m k
  ctx : Digest
  gl : ℕ
  gr : ℕ
  left : WhirTableInput.Side gl
  right : WhirTableInput.Side gr
  x : WhirMainStages.Machine k budget
  y : WhirMainStages.Machine k budget
  lc : Digest
  rc : Digest
  /-- Also recover the authenticated chain and all four slots. -/
  joint : Bool := false

namespace Case
variable (c : Case)

def verifier : WhirForkExecution.Check (WhirForkVerifier.Result c.k) :=
  let _ := c.nz
  if c.joint then WhirJointWitness.verifier c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
  else WhirGuardedWitness.verifier c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc

def missing (obs : Trace) : Prop :=
  let _ := c.nz
  if c.joint then WhirJointWitness.recover c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc obs = none
  else WhirLogWitness.recover c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc obs = none

def missed : Set World :=
  {w | let out := (run c.verifier (shared w)).run
       out.1 ≠ none ∧ c.missing out.2}

def residual : Finset Trace := (logs c.verifier).filter c.missing

theorem mass (μ : Measure World) :
    μ c.missed = ∑ r ∈ c.residual, μ (cell r) := by
  let _ := c.nz
  unfold missed residual missing
  by_cases h : c.joint = true
  · simp only [verifier,ite_eq_left h]
    exact WhirJointWitness.mass c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc μ
  · simp only [verifier,ite_eq_right h]
    exact WhirGuardedWitness.mass c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc μ

theorem risk : law c.missed ≤ 1 / 2^80 := by
  let _ := c.nz
  by_cases h : c.joint = true
  · simp only [missed,missing,verifier,ite_eq_left h]
    exact WhirJointWitness.risk c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
  · simp only [missed,missing,verifier,ite_eq_right h]
    exact WhirGuardedWitness.risk c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc

def withMode (b : Bool) : Case := { c with joint := b }

theorem mode_subset (b : Bool) : (c.withMode b).missed ⊆ (c.withMode true).missed := by
  let _ := c.nz
  cases b
  · exact WhirJointWitness.guarded_subset c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
  · exact Set.Subset.rfl

theorem mode_result (b : Bool) (w : World) :
    (run (c.withMode b).verifier (shared w)).run.1 =
      (run (c.withMode false).verifier (shared w)).run.1 ∧
    (run (c.withMode b).verifier (shared w)).run.2.length ≤ 2^47 := by
  let _ := c.nz
  cases b
  · exact ⟨rfl,WhirGuardedWitness.calls c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w⟩
  · exact WhirJointWitness.preserves c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w

end Case

section
variable {A : Type} (pick : OracleProgram.Program A)

def record : WhirForkExecution.Check A :=
  OracleProgram.bind pick fun c => .pure (some c)

theorem recorded (w : World) :
    (run (record pick) (shared w)).run =
      (some (run pick (shared w)).run.1,(run pick (shared w)).run.2) := by
  rw [record,OracleProgram.run_bind]
  simp [OracleProgram.run,NativeTranscript.Execution]
  rfl

def chosen (l : Trace) := (run pick (shared (tape l))).run.1

theorem fixed (l : Trace) (mem : l ∈ logs (record pick)) (w : World) (hw : w ∈ cell l) :
    (run pick (shared w)).run.1 = chosen pick l := by
  rw [cell_eq _ _ mem] at hw
  have ht := (Finset.mem_filter.mp mem).2.1
  have eq : (run (record pick) (shared w)).run.2 = l := hw
  have truth := (OracleProgram.run_replay (record pick)).truthful (shared (tape l))
  rw [ht] at truth
  have agree : Agrees (shared (tape l)) (run (record pick) (shared w)).run.2 := by
    rw [eq]
    exact truth
  have same := congrArg Prod.fst ((OracleProgram.run_replay (record pick)).replay _ _ agree)
  rw [recorded,recorded] at same
  exact Option.some.inj same.symm

theorem partition (μ : Measure World) :
    μ Set.univ = ∑ l ∈ logs (record pick), μ (cell l) := by
  have eq := WhirAuxFinish.sum_mass (record pick) μ Set.univ
    (fun _ => Iff.rfl) (fun w _ => by rw [recorded]; simp)
  simpa using eq

end

variable (pick : OracleProgram.Program Case)

def failure : Set World := {w | w ∈ (run pick (shared w)).run.1.missed}

/-- Exact for any distribution, without independence between selection
and verification. The same stream is used in both programs. -/
theorem mass (μ : Measure World) :
    μ (failure pick) = ∑ l ∈ logs (record pick),
      ∑ r ∈ (chosen pick l).residual, μ (cell l ∩ cell r) := by
  have part := partition pick (μ.restrict (failure pick))
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at part
  rw [part]
  apply Finset.sum_congr rfl
  intro l mem
  have meas : MeasurableSet (cell l) := assignment_measurable _ _
  have eq : cell l ∩ failure pick = (chosen pick l).missed ∩ cell l := by
    ext w
    rw [Set.mem_inter_iff,Set.mem_inter_iff,and_comm]
    exact and_congr_left fun hw => by
      change w ∈ (run pick (shared w)).run.1.missed ↔ _
      rw [fixed pick l mem w hw]
  rw [Measure.restrict_apply meas,eq,← Measure.restrict_apply' meas,Case.mass]
  apply Finset.sum_congr rfl
  intro r _
  rw [Measure.restrict_apply' meas,Set.inter_comm]

/-- Only excess joint mass on compatible missing-witness pairs is
charged. The selector marginal is taken under the actual measure. -/
def excess (μ : Measure World) (ρ : ENNReal) :=
  ∑ l ∈ logs (record pick), ∑ r ∈ (chosen pick l).residual,
    (μ (cell l ∩ cell r) - μ (cell l) * ρ * law (cell r))

theorem transfer (μ : Measure World) (ρ : ENNReal) :
    μ (failure pick) ≤ μ Set.univ * ρ * (1 / 2^80) + excess pick μ ρ := by
  rw [mass,partition,Finset.sum_mul,Finset.sum_mul,excess,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  have risk := mul_le_mul_right (chosen pick l).risk (μ (cell l) * ρ)
  rw [Case.mass] at risk
  refine le_trans ?_ (add_le_add_left risk _)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [add_comm]
  exact le_tsub_add

/-- Distinct byte reuse is counted only along possible failed runs. -/
def Limited (k : ℕ) :=
  ∀ l ∈ logs (record pick), ∀ r ∈ (chosen pick l).residual,
    (cell l ∩ cell r).Nonempty → overlap l r ≤ k

theorem risk (k : ℕ) (limit : Limited pick k) :
    law (failure pick) ≤ (256 : ENNReal)^k * (1 / 2^80) := by
  have zero : excess pick law (256^k) = 0 := by
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun r hr => ?_
    exact tsub_eq_zero_of_le (reuse l r k (limit l hl r hr))
  simpa only [zero,add_zero,measure_univ,one_mul] using transfer pick law (256^k)

theorem fresh (disjoint : ∀ l ∈ logs (record pick), ∀ r ∈ (chosen pick l).residual,
    (cell l ∩ cell r).Nonempty → Disjoint (seen l) (seen r)) :
    law (failure pick) ≤ 1 / 2^80 := by
  have bound : Limited pick 0 := by
    intro l hl r hr hit
    simp [overlap,Finset.disjoint_iff_inter_eq_empty.mp (disjoint l hl r hr hit)]
  simpa using risk pick 0 bound

/-- Every failed response lies in a residual cell of its own case. -/
theorem Case.cover (c : Case) (w : World) (h : w ∈ c.missed) :
    ∃ r ∈ c.residual, w ∈ cell r := by
  let p := c.verifier
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp
    (show (run p (shared w)).run.1 ≠ none from h.1)
  have mem := WhirPreludeCases.success (p := p) (w := w) (a := a) ha
  refine ⟨_,Finset.mem_filter.mpr ⟨mem,h.2⟩,?_⟩
  rw [cell_eq p _ mem]
  exact rfl

def covered (s : Finset Trace) := ⋃ r ∈ s, cell r

/-- Arbitrary choices, even with unrestricted access to the response
function, are covered by the union of their possible failed traces. -/
theorem arbitrary (choose : World → Case) (s : Finset Trace)
    (includes : ∀ w, (choose w).residual ⊆ s) (μ : Measure World) :
    μ {w | w ∈ (choose w).missed} ≤ ∑ r ∈ s, μ (cell r) := by
  refine (measure_mono (show _ ⊆ covered s from ?_)).trans (measure_biUnion_finset_le s cell)
  intro w h
  obtain ⟨r,hr,m⟩ := (choose w).cover w h
  exact Set.mem_iUnion₂.mpr ⟨r,includes w hr,m⟩

/-- Deduplicate by the entire set of failed traces. Different inputs
may have exactly the same set, even when all their reads overlap. -/
def families := (logs (record pick)).image fun l => (chosen pick l).residual

theorem reached (w : World) :
    (run pick (shared w)).run.1.residual ∈ families pick := by
  have ok : (run (record pick) (shared w)).run.1 = some (run pick (shared w)).run.1 := by
    rw [recorded]
  have mem := WhirPreludeCases.success (p := record pick) (w := w) ok
  have hw : w ∈ cell (run (record pick) (shared w)).run.2 := by
    rw [cell_eq _ _ mem]
    exact rfl
  exact Finset.mem_image.mpr ⟨_,mem,congrArg Case.residual (fixed pick _ mem w hw).symm⟩

theorem unique_logs (μ : Measure World) :
    μ (failure pick) ≤ ∑ r ∈ (families pick).biUnion id, μ (cell r) :=
  arbitrary (fun w => (run pick (shared w)).run.1) _
    (fun w _ hr => Finset.mem_biUnion.mpr ⟨_,reached pick w,hr⟩) μ

theorem family_risk :
    law (failure pick) ≤ ((families pick).card : ENNReal) * (1 / 2^80) := by
  have sub : failure pick ⊆ ⋃ s ∈ families pick, covered s := by
    intro w h
    obtain ⟨r,hr,m⟩ := Case.cover (run pick (shared w)).run.1 w h
    exact Set.mem_iUnion₂.mpr ⟨_,reached pick w,Set.mem_iUnion₂.mpr ⟨r,hr,m⟩⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ covered).trans ?_)
  have total : ((families pick).card : ENNReal) * (1 / 2^80) = ∑ _s ∈ families pick, (1 / 2^80 : ENNReal) := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [total]
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hs
  exact (measure_biUnion_finset_le _ cell).trans
    (((chosen pick l).mass law).symm.le.trans (chosen pick l).risk)

def Case.trace (c : Case) (w : World) : Trace :=
  (run c.verifier (shared w)).run.2

theorem Case.trace_eq (c : Case) (r : Trace) (m : r ∈ c.residual)
    (w : World) (h : w ∈ cell r) : c.trace w = r := by
  let p := c.verifier
  rw [cell_eq p _ (Finset.mem_filter.mp m).1] at h
  exact h

/-- A tail event defined entirely by the two actual logs. It does not
inspect witness recovery and does not assume worst-case disjointness. -/
def heavy (k : ℕ) : Set World :=
  {w | let out := (run pick (shared w)).run
       k < overlap out.2 (out.1.trace w)}

theorem heavy_pair (k : ℕ) (l : Trace) (hl : l ∈ logs (record pick))
    (r : Trace) (hr : r ∈ (chosen pick l).residual) (big : k < overlap l r) :
    cell l ∩ cell r ⊆ heavy pick k := by
  rintro w ⟨a,b⟩
  have choice := fixed pick l hl w a
  rw [cell_eq _ _ hl] at a
  have eq : (run (record pick) (shared w)).run.2 = l := a
  rw [recorded] at eq
  change (run pick (shared w)).run.2 = l at eq
  change k < overlap (run pick (shared w)).run.2 ((run pick (shared w)).run.1.trace w)
  rw [eq,choice,(chosen pick l).trace_eq r hr w b]
  exact big

theorem tail (k : ℕ) :
    law (failure pick) ≤ (256 : ENNReal)^k * (1 / 2^80) + law (heavy pick k) := by
  have charge : excess pick law (256^k) ≤ law (heavy pick k) := by
    let μ := law.restrict (heavy pick k)
    have cap : μ (failure pick) ≤ law (heavy pick k) :=
      (measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _)
    refine le_trans ?_ cap
    rw [mass]
    apply Finset.sum_le_sum
    intro l hl
    apply Finset.sum_le_sum
    intro r hr
    by_cases small : overlap l r ≤ k
    · rw [tsub_eq_zero_of_le (reuse l r k (fun _ => small))]
      exact bot_le
    have meas : MeasurableSet (cell l ∩ cell r) :=
      (assignment_measurable _ _).inter (assignment_measurable _ _)
    rw [show μ = law.restrict (heavy pick k) from rfl,Measure.restrict_apply meas,
      Set.inter_eq_self_of_subset_left (heavy_pair pick k l hl r hr (lt_of_not_ge small))]
    exact tsub_le_self
  have bound := transfer pick law (256^k)
  rw [measure_univ,one_mul] at bound
  exact bound.trans (add_le_add le_rfl charge)

/-- The certification conclusion is for the output of the chosen
instance, with the same response function used for selection. -/
def Case.Certified (c : Case) (w : World) : Prop :=
  let _ := c.nz
  let out := (run c.verifier (shared w)).run
  if c.joint then
    ∀ a p o, out.1 = some (a,p,o) →
      ∃ data, WhirJointWitness.recover c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
          c.reg c.ctx c.left c.right c.x c.y c.lc c.rc out.2 = some data ∧
        ∀ v, Agrees (shared v) out.2 →
          (run c.verifier (shared v)).run = (some (a,p,o),out.2) ∧
          WhirJointWitness.certifies c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
            c.reg c.ctx c.left c.right c.x c.y c.lc c.rc v a p o data
  else
    ∀ a p o, out.1 = some (a,p,o) →
      ∃ data, WhirLogWitness.recover c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
          c.reg c.ctx c.left c.right c.x c.y c.lc c.rc out.2 = some data ∧
        WhirLogWitness.certifies c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
          c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o data

theorem Case.valid (c : Case) (w : World) (outside : w ∉ c.missed) : c.Certified w := by
  let _ := c.nz
  by_cases h : c.joint = true
  · simp only [Certified,missed,missing,verifier,ite_eq_left h] at outside ⊢
    exact fun a p o yes => WhirJointWitness.uniform c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o yes outside
  · simp only [Certified,missed,missing,verifier,ite_eq_right h] at outside ⊢
    exact WhirGuardedWitness.valid c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w outside

theorem certified (w : World) (outside : w ∉ failure pick) :
    (run pick (shared w)).run.1.Certified w :=
  Case.valid _ w outside

/-- The same exceptional set covers both wrappers, even when the mode
is chosen with full knowledge of the oracle. -/
theorem Case.both (c : Case) :
    law {w | ∃ b, ¬ (c.withMode b).Certified w} ≤ 1 / 2^80 := by
  refine le_trans (measure_mono ?_) (c.withMode true).risk
  rintro w ⟨b,bad⟩
  exact c.mode_subset b (by by_contra h; exact bad ((c.withMode b).valid w h))

/-- Keep all selected inputs and request joint recovery. -/
def jointPick := OracleProgram.bind pick fun c => .pure (c.withMode true)

theorem joint_run (w : World) :
    (run (jointPick pick) (shared w)).run =
      ((run pick (shared w)).run.1.withMode true,(run pick (shared w)).run.2) := by
  rw [jointPick,OracleProgram.run_bind]
  simp [OracleProgram.run,NativeTranscript.Execution]
  rfl

/-- Every bound on the joint selector's failures covers arbitrary
postselection of the mode. This works for any measure. -/
theorem both_subset :
    {w | ∃ b, ¬ ((run pick (shared w)).run.1.withMode b).Certified w} ⊆
      failure (jointPick pick) := by
  rintro w ⟨b,bad⟩
  change w ∈ (run (jointPick pick) (shared w)).run.1.missed
  rw [joint_run]
  let c := (run pick (shared w)).run.1
  exact c.mode_subset b (by by_contra h; exact bad ((c.withMode b).valid w h))

theorem both_risk :
    law {w | ∃ b, ¬ ((run pick (shared w)).run.1.withMode b).Certified w} ≤
      ((families (jointPick pick)).card : ENNReal) * (1 / 2^80) :=
  (measure_mono (both_subset pick)).trans (family_risk (jointPick pick))

end
end FormalProof4FHE.HasteBoots.WhirLogSelection
