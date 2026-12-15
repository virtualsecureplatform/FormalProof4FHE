module
public import FormalProof4FHE.HasteBoots.WhirChainData
public import FormalProof4FHE.HasteBoots.WhirDigestClosure

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointWitness
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude)
open WhirStageReader (Spec planAt)
open WhirRootRegistration (Registry root)
open WhirMainStages (Machine)
open WhirPointwiseAudit (failure Accepts Extracted)
open WhirWireAudit (prog reportVia)
open WhirTableInput (passes parsed groups payload)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirSharedMachine (shared)
open WhirPreludeCases (tape)
open WhirScopedReplay (active observations_eq active_valid record)
open OracleProgram (run)
open scoped Classical

open WhirRootRegistration (packets)
open WhirStageReader (stages)
open WhirExtractionReplay (core)
open WhirRepresentative (step)
open WhirMerkleCache (past)
open WhirGuardedWitness (check exact_check)
open WhirDigestClosure (complete exact_run)
abbrev Data := WhirLogWitness.Data × WhirChainData.Data

variable {n m index : ℕ} {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def certifies (w : World) (a : Parent) (p : Wire k) (o : Output k) (data : Data) :=
  WhirLogWitness.certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    w a p o data.1 ∧
  WhirChainData.certifies pow18 d budget fuel (stages l z (packets reg)) ctx
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) w a p o data.2

def candidate (data : Data) : Set World :=
  {w | ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o ∧
    certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o data}

set_option maxHeartbeats 1000000 in
theorem stable {a b : World} {data : Data}
    (same : (past (step k) (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a).run =
      (past (step k) (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget b).run)
    (h : a ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data) :
    b ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data := by
  obtain ⟨par,p,o,accept,⟨hl,hr,report⟩,chain⟩ := h
  have sameRecord := WhirScopedReplay.coarser _ _ _ (active d ctx left right lc rc rl rr) a b same
  refine ⟨par,p,o,WhirScopedReplay.accept_stable l z pow18 d budget fuel attempts mode reg ctx
    left right x y lc rc a b sameRecord par p o accept,⟨hl,hr,?_⟩,?_⟩
  · have both : 0 < gl ∧ 0 < gr :=
      ⟨(parsed left rl _ hl).valid.nonempty,(parsed right rr _ hr).valid.nonempty⟩
    rw [core,dite_eq_left both,active,dite_eq_left both] at sameRecord
    have hit := (WhirPointwiseAudit.deterministic l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc a par p o accept).2.2.1
    exact (WhirScopedReplay.reportVia_eq l z pow18 reg ctx _ _ _ (WhirLogWitness.specific data.1)
      sameRecord par p o hit).mp report
  · have both : 0 < gl ∧ 0 < gr :=
      ⟨(parsed left rl _ hl).valid.nonempty,(parsed right rr _ hr).valid.nonempty⟩
    rw [core,dite_eq_left both] at same chain ⊢
    have hit := (WhirPointwiseAudit.deterministic l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc a par p o accept).2.2.1
    exact WhirChainData.stable pow18 d budget fuel (stages l z (packets reg)) ctx a par p o attempts
      (WhirWirePrelude.localMode d fuel attempts mode
        (WhirWireAudit.checks l z pow18 d budget fuel reg (groups left rl both.1) (groups right rr both.2) x y lc rc
          (payload left rl both.1) (payload right rr both.2)) l z (packets reg))
      hit same chain

def verifier : WhirForkExecution.Check (WhirForkVerifier.Result k) :=
  if check l z budget n then
    complete (step k) (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget
      (WhirInputAudit.verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)
  else .pure none

theorem preserves (w : World) :
    let old := (run (WhirGuardedWitness.verifier l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc) (shared w)).run
    let new := (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)
      (shared w)).run
    new.1 = old.1 ∧ new.2.length ≤ 2^47 := by
  intro old new
  dsimp only [old,new,verifier,WhirGuardedWitness.verifier]
  split
  next ok =>
    have hq := ((exact_check l z d budget n).mp ok).1
    have logs := observations_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    unfold WhirScopedReplay.observations at logs
    refine ⟨?_,(WhirDigestClosure.calls _ _ _ _ logs w).trans (by omega)⟩
    rw [exact_run _ _ _ _ logs]
    exact (WhirAuxFinish.preserves l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc w).1.symm
  · exact ⟨rfl,Nat.zero_le _⟩

abbrev output (w : World) :=
  (run (verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) (shared w)).run

theorem accepted (w : World) (a : Parent) (p : Wire k) (o : Output k) :
    (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1 = some (a,p,o) ↔
      check l z budget n = true ∧
      Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o := by
  unfold output verifier
  split
  next ok =>
    have logs := observations_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    unfold WhirScopedReplay.observations at logs
    rw [exact_run _ _ _ _ logs,and_iff_right ok]
    rfl
  next no =>
    rw [iff_false_intro no,false_and]
    exact iff_of_false (fun h => by change (none : Option (WhirForkVerifier.Result k)) = some _ at h; contradiction) id

def recover (obs : List Observation) : Option Data :=
  if h : ∃ data, tape obs ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data
  then some h.choose else none

theorem replay (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (yes : (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1 = some (a,p,o))
    (data : Data) :
    tape (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).2 ∈
        candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data ↔
      w ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data := by
  obtain ⟨ok,acc⟩ := (accepted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mp yes
  have logs := observations_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  unfold WhirScopedReplay.observations at logs
  have eq := WhirDigestClosure.restored _ _ _ _ logs w (by unfold Accepts at acc; rw [acc]; simp)
  rw [output,verifier,ite_eq_left ok]
  exact ⟨stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq,stable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq.symm⟩

theorem valid (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (yes : (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1 = some (a,p,o))
    (data : Data)
    (got : recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).2 = some data) :
    certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o data := by
  have acc := ((accepted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mp yes).2
  have mem : w ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc data := by
    apply (replay l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o yes data).mp
    unfold recover at got
    split at got
    · rename_i ex
      cases Option.some.inj got
      exact ex.choose_spec
    · contradiction
  obtain ⟨b,s,t,other,h⟩ := mem
  unfold Accepts at acc other
  rw [acc] at other
  simp only [Option.some.injEq,Prod.mk.injEq] at other
  obtain ⟨rfl,rfl,rfl⟩ := other
  exact h

def missed : Set World :=
  {w | let r := output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w
       r.1 ≠ none ∧ recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc r.2 = none}

set_option maxHeartbeats 1000000 in
theorem risk_at {bound : ENNReal}
    (cap : budget ≤ 2^46 → budget * n ≤ 2^140 → gl ≤ 2^64 → gr ≤ 2^64 →
      WhirGuardPrice.price budget n gl gr pow18 ≤ bound) :
    law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ bound := by
  by_cases ok : check l z budget n = true
  · obtain ⟨hq,hn,fl,fr⟩ := (exact_check l z d budget n).mp ok
    obtain ⟨e,sz,good⟩ := WhirInputJoint.priced l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc hq fl fr (cap hq hn)
    refine (measure_mono ?_).trans sz
    rintro w ⟨yes,no⟩
    by_contra out
    obtain ⟨⟨a,p,o⟩,hit⟩ := Option.ne_none_iff_exists'.mp yes
    have acc := ((accepted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mp hit).2
    obtain ⟨hl,hr,rep,_,chain⟩ := good w out a p o acc
    have ext : Extracted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o :=
      ⟨hl,hr,rep.2.2.2⟩
    obtain ⟨data,cert⟩ := (WhirLogWitness.exists_iff l z pow18 d budget fuel attempts mode reg ctx
      left right x y lc rc w a p o).mpr ext
    obtain ⟨trace,proof⟩ := (WhirChainData.exists_iff pow18 d budget fuel (stages l z (packets reg))
      ctx _ w a p o).mpr chain
    have here : w ∈ candidate l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc (data,trace) := by
      refine ⟨a,p,o,acc,cert,?_⟩
      have both : 0 < gl ∧ 0 < gr :=
        ⟨(parsed left rl _ hl).valid.nonempty,(parsed right rr _ hr).valid.nonempty⟩
      rw [core,dite_eq_left both]
      exact proof
    have found := (replay l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      w a p o hit (data,trace)).mpr here
    unfold recover at no
    rw [dite_eq_left (Exists.intro (data,trace) found)] at no
    contradiction
  · have empty : missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨yes,_⟩
      exact yes (by rw [output,verifier,ite_eq_right ok]; rfl)
    rw [empty,measure_empty]
    exact zero_le

/-- One ideal exception bound, with all parameter checks internal. -/
theorem risk : law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤ 1 / 2^80 := by
  exact risk_at l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    (WhirGuardPrice.wide pow18)

theorem compact (hq : budget ≤ 2^41) (hn : budget * n ≤ 2^134) :
    law (missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      1 / 2^(WhirGuardPrice.bits pow18) :=
  risk_at l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
    (fun _ _ => WhirGuardPrice.tight pow18 hq hn)

/-- The same witness works for every completion of the observed bytes. -/
theorem uniform (w : World) (a : Parent) (p : Wire k) (o : Output k)
    (yes : (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).1 = some (a,p,o))
    (outside : w ∉ missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) :
    let obs := (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).2
    ∃ data, recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc obs = some data ∧
      ∀ v, Agrees (shared v) obs →
        output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v = (some (a,p,o),obs) ∧
        certifies l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v a p o data := by
  intro obs
  have found : recover l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc obs ≠ none :=
    fun h => outside ⟨by rw [yes]; simp,h⟩
  obtain ⟨data,h⟩ := Option.ne_none_iff_exists'.mp found
  refine ⟨data,h,?_⟩
  intro v agree
  have eq : output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v =
      output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w :=
    (OracleProgram.run_replay _).replay (shared w) (shared v) agree
  refine ⟨?_,valid l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc v a p o
    (by rw [eq,yes]) data (by rw [eq]; exact h)⟩
  rw [eq]
  exact Prod.ext yes rfl

theorem determined (w : World) :
    tape (output l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w).2 ∈
      missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ↔
      w ∈ missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  let c := verifier l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  have eq := (OracleProgram.run_replay c).replay (shared w) _
    (WhirPreludeCases.truthful ((OracleProgram.run_replay c).truthful (shared w)))
  simp only [missed,Set.mem_ofPred_eq,output]
  rw [eq]

open WhirPreludeCases (logs)
open WhirAuxFinish (cell)
open WhirSharedMachine (view)

/-- Requesting only the extraction witness cannot create a new failure.
This inclusion holds pointwise even if the wrapper is chosen after seeing replies. -/
theorem guarded_subset :
    WhirGuardedWitness.missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ⊆
      missed l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  intro w h
  by_cases ok : check l z budget n = true
  · rw [WhirGuardedWitness.missed_eq l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ok] at h
    obtain ⟨a,p,o,acc,bad⟩ := h
    have yes := (accepted l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mpr ⟨ok,acc⟩
    by_contra outside
    obtain ⟨data,got,_⟩ := uniform l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o yes outside
    have cert := valid l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o yes data got
    exact bad ((WhirLogWitness.exists_iff l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o).mp
      ⟨data.1,cert.1⟩)
  · rw [WhirGuardedWitness.rejected l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ok] at h
    exact False.elim h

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
  simp only [missed,output,Set.mem_ofPred_eq,eq,and_iff_right (Option.isSome_iff_ne_none.mp ok)]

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
end FormalProof4FHE.HasteBoots.WhirJointWitness
