module
public import FormalProof4FHE.HasteBoots.WhirPointwiseAudit

@[expose] public section
/-! Transport extraction witnesses between byte assignments with identical
machine observations and cache reveals. -/
namespace FormalProof4FHE.HasteBoots.WhirExtractionReplay
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay
open WhirSharedMachine (history shared)
open WhirMerkleCache (past cache)
open WhirGkrSchedule (At Timeline)
open WhirGkrTape (Path)
open WhirGkrBooks (Located)
open WhirDeltaParent (Observed child fork)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open NativeRootMessage (Digest)
open WhirGoldFour (K)

variable {s : Setup} {n m : ℕ} {pr : Digest} {u v : World} {obs : List Observation}

theorem recorded {A : Type} (p : OracleProgram.Program A)
    (truth : Agrees (shared v) obs)
    (sub : ∀ o ∈ (OracleProgram.run p (shared u)).run.2, o ∈ obs) :
    (OracleProgram.run p (shared v)).run = (OracleProgram.run p (shared u)).run :=
  (OracleProgram.run_replay p).replay _ _ (fun o mem => truth o (sub o mem))

theorem at_copy {pre post tag : Input} {pos : ℕ} {z : K}
    (truth : Agrees (shared v) obs) (h : At pr u obs pre post tag pos z) :
    At pr v obs pre post tag pos z := by
  obtain ⟨xs,ys,left,right,len,f,st,draw,value,sub⟩ := h
  refine ⟨xs,ys,left,right,len,f,st,?_,value,?_⟩
  · unfold WhirRowSearch.draw at draw sub ⊢
    rw [recorded _ truth sub]
    exact draw
  · unfold WhirRowSearch.draw at sub ⊢
    rw [recorded _ truth sub]
    exact sub

theorem timeline_copy {pre post : Input} {c : Chain s n m}
    (truth : Agrees (shared v) obs) (h : Timeline pr u obs pre post c) :
    Timeline pr v obs pre post c :=
  ⟨at_copy truth h.first,at_copy truth h.mask,fun j => at_copy truth (h.alpha j),
    fun j => at_copy truth (h.mu j),fun j i => at_copy truth (h.rho j i),h.children,h.poly⟩

variable {S R : Type} {step : S → OracleMachine.Command S R} {start : S} {q index : ℕ}

theorem located_copy {comm : WhirCacheAgreement.Commitments} {c : Chain s n m}
    {p : WhirDeltaParent.Parent} {first post : Input}
    (eq : history step q start v = history step q start u)
    (h : Located pr step start q index u comm c p first post) :
    Located pr step start q index v comm c p first post := by
  have truth : Agrees (shared v) (history step q start u).2 := by
    rw [← eq]
    exact (OracleProgram.run_replay _).truthful _
  obtain ⟨early,aux,obs,⟨fuel,attempts,tables⟩,time⟩ := h
  have fr := recorded (fork pr p) truth (fun _ ho => obs.subset ho)
  have ch : child pr p v = child pr p u := by
    apply Option.some.inj
    rw [← WhirDeltaParent.actual,← WhirDeltaParent.actual,fr]
  unfold Located Observed
  rw [eq,fr]
  refine ⟨early,aux,obs,⟨fuel,attempts,?_⟩,timeline_copy truth time⟩
  rw [ch]
  unfold WhirForkExecution.Passed
  rw [recorded _ truth (fun _ ho => tables.2.subset ho)]
  exact tables

theorem located_iff (eq : history step q start v = history step q start u)
    (comm : WhirCacheAgreement.Commitments) (c : Chain s n m)
    (p : WhirDeltaParent.Parent) (first post : Input) :
    Located pr step start q index v comm c p first post ↔
    Located pr step start q index u comm c p first post :=
  ⟨located_copy eq.symm,located_copy eq⟩

theorem old_eq (eq : (past step start q v).run = (past step start q u).run)
    (d : Digest) (tag pre : Input) :
    WhirCacheAgreement.oldAt step start q d tag pre v =
      WhirCacheAgreement.oldAt step start q d tag pre u := by
  unfold WhirCacheAgreement.oldAt WhirStoppedCache.frozenCache WhirStoppedCache.before
  rw [WhirMerkleCache.cut_stable _ _ _ q q u v eq (WhirMerkleCache.cut_le _ _ _ q u)]
  exact (WhirMerkleCache.stable step start (WhirMerkleCache.cut_le _ _ _ q u) u v eq).2

open WhirStageReader (Spec planAt)
open WhirRootRegistration (Registry packets root)
open WhirLookupRegistration (Prelude)
open WhirForkVerifier (Wire Output)
open WhirAuxFork (Parent)
open WhirWireAudit (prog ExtractionReport)
open WhirTableInput (passes parsed groups payload)
open WhirMainStages (Machine)

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) [NeZero k]
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (lg : Digest → WhirLiftCache.Groups gl rl) (rg : Digest → WhirLiftCache.Groups gr rr)
    (run : WhirForkExecution.Check (WhirForkVerifier.Result k))

theorem report_eq
    (eq : (past (WhirRepresentative.step k) run q v).run =
      (past (WhirRepresentative.step k) run q u).run)
    (a : Parent) (p : Wire k) (o : Output k) :
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run v a p o ↔
    ExtractionReport (index := index) l z pow18 pr q reg ctx lg rg run u a p o := by
  obtain ⟨hist,mem⟩ := WhirMerkleCache.stable _ _ (le_refl q) _ _ eq
  unfold ExtractionReport WhirWireAudit.reportVia
  dsimp only
  erw [old_eq eq]
  simp only [WhirLiftFreeze.Result,WhirAddressIdentity.Proven,located_iff hist,mem]

end

open WhirPointwiseAudit (failure Accepts Extracted)
open MeasureTheory
open scoped Classical

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def core : WhirForkExecution.Check (WhirForkVerifier.Result k) :=
  if h : 0 < gl ∧ 0 < gr then
    prog l z pow18 d budget fuel attempts mode reg ctx
      (groups left rl h.1) (groups right rr h.2) x y lc rc
      (payload left rl h.1) (payload right rr h.2)
  else .pure none

theorem stable (a b : World)
    (same : (past (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a).run =
      (past (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget b).run)
    (h : a ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) :
    b ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  obtain ⟨par,p,o,accept,miss⟩ := h
  obtain ⟨lp,rp,ok,hl,hr⟩ := (WhirInputAudit.accepted l z pow18 d budget fuel attempts
    mode reg ctx left right x y lc rc a _).mp accept
  rw [core, dite_eq_left (show 0 < gl ∧ 0 < gr from ⟨lp,rp⟩)] at same
  have hrun (w : World) := WhirFinishedAudit.run_eq l z pow18 d budget fuel attempts mode reg ctx
    (groups left rl lp) (groups right rr rp) x y lc rc (payload left rl lp) (payload right rr rp) w
  dsimp only at hrun
  refine ⟨par,p,o,?_,?_⟩
  · refine (WhirInputAudit.accepted l z pow18 d budget fuel attempts
      mode reg ctx left right x y lc rc b _).mpr ⟨lp,rp,?_,hl,hr⟩
    unfold WhirInputAudit.base at ok ⊢
    rw [hrun] at ok ⊢
    have logs := congrArg Prod.snd same
    unfold WhirPacketMass.logOf at ok ⊢
    rw [← logs]
    exact ok
  · rintro ⟨_,_,report⟩
    exact miss ⟨hl,hr,(report_eq l z pow18 reg ctx _ _ _ same par p o).mpr report⟩
end

open WhirPacketMass (logs logOf weight restore present)
open WhirPreludeCases (tape)

/-- A replay cell fixes only the distinct bytes in this completed log. -/
def cell (obs : List Observation) := assignment (footprint obs) (tape obs)

section
variable (st : S → OracleMachine.Command S R) (s₀ : S) (b : ℕ)

theorem stream_only (log : List Observation) (mem : log ∈ logs st s₀ b)
    (c : Coordinate) (hc : c ∈ footprint log) : ∃ x, c = .inl x := by
  have eq : logOf st s₀ b (tape log) = log := (Finset.mem_filter.mp mem).2
  rw [← eq] at hc
  obtain ⟨o,ho,inc⟩ := Finset.mem_biUnion.mp hc
  have only (x : Input) (i : ℕ) (bs : List InputIndexedOracle.Byte)
      (h : c ∈ coordinates (.output x i bs)) : ∃ y, c = .inl y := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,rfl⟩
  have hs := List.mem_toFinset.mp ho
  simp only [logOf,past,WriterT.run_mk,List.mem_append,List.mem_map] at hs
  rcases hs with ⟨entry,_,rfl⟩ | ⟨x,_,rfl⟩
  · cases entry with
    | start => simp [WhirSharedMachine.view,coordinates] at inc
    | output => exact only _ _ _ inc
    | hash => exact only _ _ _ inc
  · exact only _ _ _ inc

theorem cell_eq (log : List Observation) (mem : log ∈ logs st s₀ b) :
    cell log = {w | logOf st s₀ b w = log} := by
  have eq : logOf st s₀ b (tape log) = log := (Finset.mem_filter.mp mem).2
  have h := fiber_eq_assignment (WhirMerkleCache.replay st s₀ b) (tape log)
  change _ = assignment (footprint (logOf st s₀ b (tape log))) (tape log) at h
  rw [eq] at h
  rw [cell,← h]
  ext w
  exact ⟨fun same => (congrArg Prod.snd same).trans eq,fun same => by
    change logOf st s₀ b w = log at same
    rw [← same]
    exact (restore st s₀ b w).symm⟩

def excess (μ : Measure World) := ∑ log ∈ logs st s₀ b, (μ (cell log) - weight log)

theorem excess_zero (μ : Measure World)
    (upper : ∀ log ∈ logs st s₀ b, μ (cell log) ≤ weight log) :
    excess st s₀ b μ = 0 :=
  Finset.sum_eq_zero fun log h => tsub_eq_zero_of_le (upper log h)

theorem ideal_zero : excess st s₀ b law = 0 := by
  apply excess_zero
  intro log _
  rw [cell,assignment_mass]
  exact le_rfl

/-- A finite upper bound on distinct byte positions for this fixed
machine and budget. It is not a bound on the number of commands. -/
def spanBytes := (logs st s₀ b).sup (fun log => (footprint log).card)

/-- No distribution condition is imposed on a separate digest oracle,
or on assignments larger than the largest reachable replay footprint. -/
theorem limited (μ : Measure World)
    (uniform : ∀ (cs : Finset Coordinate) (w : World),
      (∀ c ∈ cs, ∃ x, c = .inl x) → cs.card ≤ spanBytes st s₀ b →
      μ (assignment cs w) = (256 : ENNReal)⁻¹ ^ cs.card) :
    excess st s₀ b μ = 0 := by
  apply excess_zero
  intro log h
  exact (uniform _ (tape log) (stream_only st s₀ b log h)
    (Finset.le_sup (f := fun l => (footprint l).card) h)).le

theorem footprint_stable (a b' : World)
    (same : ∀ x, .inl x ∈ footprint (logOf st s₀ b a) → b' (.inl x) = a (.inl x)) :
    (past st s₀ b b').run = (past st s₀ b a).run := by
  apply replay_of_same (WhirMerkleCache.replay st s₀ b)
  intro c hc
  obtain ⟨x,h⟩ := stream_only st s₀ b _ (present st s₀ b a) c hc
  subst c
  exact same x hc

theorem mass (μ : Measure World) (event : Set World)
    (det : ∀ a b', (past st s₀ b a).run = (past st s₀ b b').run → a ∈ event → b' ∈ event) :
    μ event = ∑ log ∈ (logs st s₀ b).filter (fun log => tape log ∈ event), μ (cell log) := by
  let ls := (logs st s₀ b).filter (fun log => tape log ∈ event)
  have cover : event = ⋃ log ∈ ls, cell log := by
    ext w
    constructor
    · intro hw
      have mem := present st s₀ b w
      refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
        ⟨mem,det _ _ (restore st s₀ b w).symm hw⟩,?_⟩
      rw [cell_eq _ _ _ _ mem]
      exact rfl
    · intro hw
      obtain ⟨log,mem,incl⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨hl,good⟩ := Finset.mem_filter.mp mem
      rw [cell_eq _ _ _ _ hl] at incl
      change logOf st s₀ b w = log at incl
      rw [← incl] at good
      exact det _ _ (restore st s₀ b w) good
  have dis : Set.PairwiseDisjoint ↑ls cell := by
    intro i hi j hj ne
    change Disjoint (cell i) (cell j)
    rw [cell_eq st s₀ b _ (Finset.mem_filter.mp hi).1,cell_eq st s₀ b _ (Finset.mem_filter.mp hj).1]
    exact Set.disjoint_left.mpr fun _ a b' => ne (Eq.trans (Eq.symm a) b')
  exact (congrArg μ cover).trans (measure_biUnion_finset dis fun _ _ => assignment_measurable _ _)

/-- A one-sided likelihood estimate only on a superset of the event
suffices. Arbitrary probability shifts outside it have no cost. -/
theorem restricted (μ : Measure World) (event keep : Set World) (ρ : ENNReal)
    (det : ∀ a b', (past st s₀ b a).run = (past st s₀ b b').run → a ∈ event → b' ∈ event)
    (sub : event ⊆ keep) :
    μ event ≤ ρ * law event +
      ∑ log ∈ (logs st s₀ b).filter (fun log => tape log ∈ keep),
        (μ (cell log) - ρ * weight log) := by
  rw [mass st s₀ b μ event det, WhirPacketMass.mass st s₀ b event det, Finset.mul_sum]
  let ls := (logs st s₀ b).filter (fun log => tape log ∈ event)
  calc
    _ ≤ ∑ log ∈ ls, (ρ * weight log + (μ (cell log) - ρ * weight log)) := by
      apply Finset.sum_le_sum
      intro log _
      rw [add_comm]
      exact le_tsub_add
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum_of_subset
      intro log h
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem,sub hit⟩

theorem compare (μ : Measure World) (event : Set World)
    (det : ∀ a b', (past st s₀ b a).run = (past st s₀ b b').run → a ∈ event → b' ∈ event) :
    μ event ≤ law event + excess st s₀ b μ := by
  simpa [excess] using restricted st s₀ b μ event Set.univ 1 det (Set.subset_univ _)

end

section
variable {br ks : Setup} {k gl gr rl rr pl pk : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

def deviation (μ : Measure World) := excess (WhirRepresentative.step k)
  (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget μ

theorem same_failure (a b : World)
    (same : ∀ addr, .inl addr ∈ footprint (logOf (WhirRepresentative.step k)
      (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a) →
      b (.inl addr) = a (.inl addr)) :
    a ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ↔
    b ∈ failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc := by
  have eq := footprint_stable (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget a b same
  have det := stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
  exact ⟨det a b eq.symm,det b a eq⟩

def acceptedLogs := (logs (WhirRepresentative.step k)
    (core l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) budget).filter
    (fun log => ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc
      (tape log) a p o)

/-- The likelihood test uses ordinary acceptance, without consulting
the extraction witness or imposing any condition on rejected logs. -/
theorem accepted_transfer_joint (μ : Measure World) (ρ : ENNReal)
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140) (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      ρ * (1 / 2^80) +
      ∑ log ∈ acceptedLogs l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc,
        (μ (cell log) - ρ * weight log) := by
  let keep : Set World := {w | ∃ a p o, Accepts l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc w a p o}
  have sub : failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc ⊆ keep := by
    rintro w ⟨a,p,o,h,_⟩
    exact ⟨a,p,o,h⟩
  exact (restricted _ _ _ μ _ keep ρ (stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) sub).trans
    (add_le_add (mul_le_mul_right (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hn fl fr) ρ) le_rfl)

/-- Specialization to the separate limits checked by the existing preflight. -/
theorem accepted_transfer (μ : Measure World) (ρ : ENNReal)
    (hq : budget ≤ 2^46) (hn : n ≤ 2^48) (fl : (planAt l d).Fits) (fr : (planAt z d).Fits) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      ρ * (1 / 2^80) +
      ∑ log ∈ acceptedLogs l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc,
        (μ (cell log) - ρ * weight log) :=
  accepted_transfer_joint l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc μ ρ hq
    (WhirCausalVerifier.ledger_limit hq hn) fl.admissible fr.admissible

theorem transfer_joint (μ : Measure World) (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      1 / 2^80 + deviation l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc μ :=
  (compare _ _ _ μ _ (stable l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc)).trans
    (add_le_add (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hn fl fr) le_rfl)

/-- Specialization to the separate limits checked by the existing preflight. -/
theorem transfer (μ : Measure World) (hq : budget ≤ 2^46) (hn : n ≤ 2^48)
    (fl : (planAt l d).Fits) (fr : (planAt z d).Fits) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      1 / 2^80 + deviation l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc μ :=
  transfer_joint l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc μ hq
    (WhirCausalVerifier.ledger_limit hq hn) fl.admissible fr.admissible

end
end
end FormalProof4FHE.HasteBoots.WhirExtractionReplay
