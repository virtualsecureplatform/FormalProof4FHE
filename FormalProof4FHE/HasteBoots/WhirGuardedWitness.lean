module
public import FormalProof4FHE.HasteBoots.WhirLogWitness
public import FormalProof4FHE.HasteBoots.WhirPlanBudget

@[expose] public section
/-! Check the exact numerical premises before any request. On accepted
logs the only residual distribution comparison is for a missing witness. -/
namespace FormalProof4FHE.HasteBoots.WhirGuardedWitness
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirStageReader (Spec planAt)
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude)
open WhirMainStages (Machine)
open WhirRootRegistration (Registry)
open WhirSharedMachine (shared view)
open WhirLogWitness (recover certifies)
open WhirAuxFinish (cell)
open WhirPreludeCases (tape logs)
open OracleProgram (run)
noncomputable section

/-- Only check the routes if the degrees exceed the allowance. -/
def stage {p r : ℕ} (s : Spec p r) : Bool :=
  decide ((s.book.parts s.j).degree + s.t ≤ 2^48) ||
    decide (∀ i, ((s.book.parts s.j).route i).isLeft = false)

theorem stage_iff {p r : ℕ} (s : Spec p r) (d : Digest) :
    stage s = true ↔ (planAt s d).DegreeBound := by
  simp only [stage,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (ok|empty) ⟨i,ref,h⟩
    · exact ok
    · change (s.book.parts s.j).route i = .inl ref at h
      have bad := empty i
      rw [h] at bad
      contradiction
  · intro fits
    by_cases ok : (s.book.parts s.j).degree + s.t ≤ 2^48
    · exact .inl ok
    right
    intro i
    cases h : (s.book.parts s.j).route i with
    | inl ref => exact (ok (fits ⟨i,ref,h⟩)).elim
    | inr ref => rfl

variable {pl pk rl rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)

def check (q n : ℕ) : Bool :=
  decide (q ≤ 2^46 ∧ q * n ≤ 2^140) && stage l && stage z

theorem exact_check (d : Digest) (q n : ℕ) :
    check l z q n = true ↔ q ≤ 2^46 ∧ q * n ≤ 2^140 ∧
      (planAt l d).DegreeBound ∧ (planAt z d).DegreeBound := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,stage_iff _ d,and_assoc]

theorem compatible (q n : ℕ) (ok : WhirPlanBudget.preflight l z q n = true) :
    check l z q n = true := by
  obtain ⟨hq,hn,fl,fr⟩ := (WhirPlanBudget.preflight_iff l z 0 q n).mp ok
  exact (exact_check l z 0 q n).mpr
    ⟨hq,WhirCausalVerifier.ledger_limit hq hn,fl.degreeBound,fr.degreeBound⟩

open scoped Classical
variable {n m index : ℕ} {br ks : Setup} {k gl gr : ℕ}
    (pow18 : Bool) (d : Digest) [NeZero k] (budget fuel attempts : ℕ)
    (mode : Prelude br ks index k) (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def verifier : WhirForkExecution.Check (WhirForkVerifier.Result k) :=
  if check l z budget n then WhirAuxFinish.verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  else .pure none

theorem unchanged (ok : WhirPlanBudget.preflight l z budget n = true) :
    verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      = WhirAuxFinish.verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  rw [verifier,ite_eq_left (compatible l z budget n ok)]

theorem calls (w : World) :
    (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.2.length ≤ 2^47 := by
  unfold verifier
  split
  next h =>
    have hq := ((exact_check l z d budget n).mp h).1
    exact (WhirAuxFinish.preserves l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).2.2.1.trans (by omega)
  · exact Nat.zero_le _

def missed : Set World :=
  {w | let out := (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run
       out.1 ≠ none ∧ recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc out.2 = none}

theorem missed_eq (ok : check l z budget n = true) :
    missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      = WhirPointwiseAudit.failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  rw [← WhirLogWitness.missed_eq]
  ext w
  have same := (WhirAuxFinish.preserves l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1
  simp only [missed,verifier,ite_eq_left ok,Set.mem_ofPred_eq,WhirLogWitness.missed,
    WhirLogWitness.log,WhirPointwiseAudit.Accepts,same]
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨⟨a,p,o⟩,h⟩ := Option.ne_none_iff_exists'.mp yes
    exact ⟨a,p,o,h,no⟩
  · rintro ⟨a,p,o,h,no⟩
    exact ⟨by rw [h]; simp,no⟩

theorem rejected (no : check l z budget n ≠ true) :
    missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc = ∅ := by
  ext w
  simp only [missed,verifier,ite_eq_right no,Set.mem_ofPred_eq,Set.notMem_empty]
  exact iff_of_false (fun h => h.1 rfl) id

theorem risk : law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ 1 / 2^80 := by
  by_cases ok : check l z budget n = true
  · obtain ⟨hq,hn,fl,fr⟩ := (exact_check l z d budget n).mp ok
    rw [missed_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ok]
    exact WhirPointwiseAudit.risk l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc hq hn fl fr
  rw [rejected l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ok,measure_empty]
  exact bot_le

/-- Outside the missed event, recovery certifies the actual output.
The witness is a function only of the public inputs and returned log. -/
theorem valid (w : World) (outside : w ∉ missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)
    (a : WhirAuxFork.Parent) (p : WhirForkVerifier.Wire k) (o : WhirForkVerifier.Output k)
    (accept : (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.1 = some (a,p,o)) :
    ∃ data, recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.2 = some data ∧
      certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o data := by
  have yes : (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.1 ≠ none := by rw [accept]; simp
  obtain ⟨data,h⟩ := Option.ne_none_iff_exists'.mp (show
    recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.2 ≠ none from
    fun no => outside ⟨yes,no⟩)
  refine ⟨data,h,?_⟩
  unfold verifier at accept h
  split at accept
  next ok =>
    rw [ite_eq_left ok] at h
    exact WhirLogWitness.valid l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o
      ((WhirAuxFinish.preserves l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1.symm.trans accept) data h
  · change (none : Option (WhirForkVerifier.Result k)) = some _ at accept
    contradiction

theorem determined (w : World) :
    tape (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run.2
      ∈ missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ↔
      w ∈ missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  by_cases ok : check l z budget n = true
  · rw [missed_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ok,verifier,ite_eq_left ok]
    exact Set.ext_iff.mp (WhirAuxFinish.observed_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) w
  rw [rejected l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ok]
  simp

def residual :=
  (logs (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)).filter
      fun obs => recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc obs = none

theorem mass (μ : Measure World) :
    μ (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) =
      ∑ obs ∈ residual l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc, μ (cell obs) := by
  rw [WhirAuxFinish.sum_mass _ μ _ (determined l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (fun _ h => h.1)]
  unfold residual
  apply congrArg (fun s => ∑ obs ∈ s, μ (cell obs))
  apply Finset.filter_congr
  intro obs mem
  obtain ⟨eq,ok⟩ := (Finset.mem_filter.mp mem).2
  change (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared (tape obs))).run.2 = obs at eq
  change (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared (tape obs))).run.1.isSome = true at ok
  simp only [missed,Set.mem_ofPred_eq,eq,and_iff_right (Option.isSome_iff_ne_none.mp ok)]

/-- No comparison of the two measures is required on rejected logs or
on accepted logs with a recovered witness. -/
theorem transfer (μ : Measure World) (ρ : ENNReal) :
    μ (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ ρ * (1 / 2^80) +
      ∑ obs ∈ residual l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc,
        (μ (cell obs) - ρ * (256 : ENNReal)⁻¹ ^ (footprint (obs.map view)).card) := by
  refine le_trans (b := ρ * law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) +
    ∑ obs ∈ residual l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc, (μ (cell obs) - ρ * law (cell obs))) ?_ ?_
  · rw [mass l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc μ,
      mass l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc law,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro obs _
    rw [add_comm]
    exact le_tsub_add
  · apply add_le_add (mul_le_mul_right (risk l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ρ)
    simp only [cell,assignment_mass,le_refl]

end
end FormalProof4FHE.HasteBoots.WhirGuardedWitness
