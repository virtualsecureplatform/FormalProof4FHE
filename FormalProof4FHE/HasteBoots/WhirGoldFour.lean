module
public import FormalProof4FHE.HasteBoots.WhirClassicalRounds
public import FormalProof4FHE.HasteBoots.GoldScalarChallengeLaw
public import FormalProof4FHE.HasteBoots.WhirCosetFold
public import FormalProof4FHE.HasteBoots.CanonicalExtensionSampler

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGoldFour
open NativeFields Polynomial
open InputIndexedOracle (World law)
open NativeTranscript (FieldPhase)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

theorem nonsquare : ∀ b : Goldilocks, b ^ 2 ≠ 7 := by
  apply NativeExtensionFields.no_power_of_witness
  · unfold Goldilocks goldilocksModulus; reduce_mod_char; decide
  · decide
  · decide
  · unfold Goldilocks goldilocksModulus; reduce_mod_char; decide

theorem neg_nonsquare : ∀ b : Goldilocks, b ^ 2 ≠ -7 := by
  apply NativeExtensionFields.no_power_of_witness
  · unfold Goldilocks goldilocksModulus; reduce_mod_char; decide
  · decide
  · decide
  · unfold Goldilocks goldilocksModulus; reduce_mod_char; decide

abbrev quad : Goldilocks[X] := X ^ 2 - C 7
abbrev quartic : Goldilocks[X] := X ^ 4 - C 7

theorem irreducible : Irreducible quartic := by
  have base : Irreducible quad := X_pow_sub_C_irreducible_of_prime Nat.prime_two nonsquare
  let : Fact (Irreducible quad) := ⟨base⟩
  have next : Irreducible (X ^ 2 - C (AdjoinRoot.root quad)) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b equal
    apply neg_nonsquare (Algebra.norm Goldilocks b)
    rw [← map_pow, equal]
    change Algebra.norm Goldilocks (AdjoinRoot.root ((X : Goldilocks[X]) ^ 2 - C 7)) = -7
    rw [norm_root_X_pow_sub_C (by decide : (2 : ℕ) ≠ 0)]
    norm_num
  change Irreducible (X ^ (2 * 2) - C (7 : Goldilocks))
  exact X_pow_mul_sub_C_irreducible base next

instance : Fact (Irreducible quartic) := ⟨irreducible⟩
abbrev K := AdjoinRoot quartic

def basis : Module.Basis (Fin 4) Goldilocks K :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Goldilocks) (by decide : (4 : ℕ) ≠ 0))).basis.reindex
    (finCongr (by simp))

theorem basis_power (i : Fin 4) : basis i = AdjoinRoot.root quartic ^ i.val := by
  simp only [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

instance : Fintype K := Fintype.ofEquiv (Fin 4 → Goldilocks) basis.equivFun.symm.toEquiv

theorem card : Fintype.card K = WhirParameters.goldExt4Size := by
  rw [Fintype.card_congr basis.equivFun.toEquiv, Fintype.card_fun, NativeFields.goldilocks_card,
    Fintype.card_fin]
  rfl

instance : CharP K goldilocksModulus :=
  charP_of_injective_algebraMap (algebraMap Goldilocks K).injective goldilocksModulus

theorem two : (2 : K) ≠ 0 := by
  have h : (2 : Goldilocks) ≠ 0 := by unfold Goldilocks goldilocksModulus; reduce_mod_char; decide
  intro z
  apply h
  apply (algebraMap Goldilocks K).injective
  rw [map_ofNat, map_zero, z]

local instance : SampleableType K := SampleableType.ofFintype _

def values (fuel count : ℕ) (phase : FieldPhase) (world : World) : Option (Fin count → K) :=
  (NativeFieldVectorLaw.values goldilocksModulus fuel (count*4) phase world).map
    (CanonicalExtensionSampler.assemble basis)

variable {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (world : World) (phase : FieldPhase)
    (selected : CausalStreamExposure.firstRead step (past world).run = some phase.pending.input)

include replay selected in
theorem conditional_uniform (dummy : NativeRootMessage.Digest) (fuel count : ℕ)
    (event : (Fin count → K) → Prop) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values fuel count phase other).elim False event} =
      BudgetedUniformSequence.completion (CanonicalCoefficientVector.scalar goldilocksModulus 1)
        fuel (count*4) * Pr{let v ← $ᵗ (Fin count → K)}[event v] := by
  have native := NativeFieldVectorLaw.conditional_uniform replay world NativeGoldColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape
    (NativeGoldBatchFamilyAvailability.reconstructed dummy (past world).run.2)
    (NativeGoldBatchFamilyAvailability.reconstructed_hash dummy (past world).run.2)
    goldilocksModulus (by decide +kernel) fuel (count*4) phase
    (CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length)
    (fun coefficients => event (CanonicalExtensionSampler.assemble basis coefficients))
  rw [CanonicalExtensionSampler.uniform_assembly] at native
  simpa only [values,Option.elim_map,Function.comp_def] using native

include replay selected in
theorem eventual (dummy : NativeRootMessage.Digest) (count : ℕ) (event : (Fin count → K) → Prop) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel count phase other).elim False event} ≤
        Pr{let v ← $ᵗ (Fin count → K)}[event v] := by
  have native := NativeFieldVectorLaw.eventual_le_uniform replay world NativeGoldColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape
    (NativeGoldBatchFamilyAvailability.reconstructed dummy (past world).run.2)
    (NativeGoldBatchFamilyAvailability.reconstructed_hash dummy (past world).run.2)
    goldilocksModulus (by decide +kernel) (count*4) phase
    (CausalStreamExposure.firstRead_fresh step (past world).run phase.pending.input selected world phase.consumed.length)
    (fun coefficients => event (CanonicalExtensionSampler.assemble basis coefficients))
  rw [CanonicalExtensionSampler.uniform_assembly] at native
  simpa only [values,Option.elim_map,Function.comp_def] using native

open WhirCosetFold Finset
theorem singleton_count {T : Type} [Fintype T] (event : T → Prop) : (univ.filter fun v : Fin 1 → T => event (v 0)).card ≤ (univ.filter event).card := by
    apply card_le_card_of_injOn (fun v => v 0)
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro x _ y _ h
      funext i
      rw [Subsingleton.elim i 0]
      exact h

section
variable {T : Type} [Field T] [Fintype T] [DecidableEq T]
def collapse {k N : ℕ} (xs : Fin N → Block T k)
    (v w : Fin N → Block T (k+1)) (α : T) : Prop :=
  ∃ j, v j ≠ w j ∧ layer (xs j) (v j) α = layer (xs j) (w j) α

theorem collapse_card (two : (2:T) ≠ 0) {k N : ℕ} (xs : Fin N → Block T k) (nz : ∀ i j, xs i j ≠ 0)
    (v w : Fin N → Block T (k+1)) :
    (univ.filter (collapse xs v w)).card ≤ N := by
  let hit := fun j => univ.filter fun α => v j ≠ w j ∧
    layer (xs j) (v j) α = layer (xs j) (w j) α
  have cover : univ.filter (collapse xs v w) ⊆ univ.biUnion hit := by
    intro α h
    obtain ⟨j,hj⟩ := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have bound (j : Fin N) : (hit j).card ≤ 1 := by
    apply card_le_one.mpr
    intro α ha β hb
    exact layer_unique two _ (nz j) _ _ (mem_filter.mp ha).2.1 _ _
      (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2
  exact (card_le_card cover).trans (card_biUnion_le.trans
    ((sum_le_sum (fun j _ => bound j)).trans (by simp)))


theorem combined (two : (2:T) ≠ 0) {k N : ℕ} (xs : Fin N → Block T k) (nz : ∀ i j, xs i j ≠ 0)
    (v w : Fin N → Block T (k+1)) (sent honest : T[X]) (different : sent ≠ honest)
    (d : ℕ) (ds : sent.natDegree ≤ d) (dh : honest.natDegree ≤ d)
    [dec : DecidablePred (fun α => sent.eval α = honest.eval α ∨ collapse xs v w α)] :
    (univ.filter (fun α => sent.eval α = honest.eval α ∨ collapse xs v w α)).card ≤ d+N := by
  have h := PackedSumcheckProbability.agreement_card sent honest d different ds dh
  refine (card_le_card ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add h (collapse_card two xs nz v w)))
  intro α ha
  rcases (mem_filter.mp ha).2 with e|e
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)

end

set_option maxHeartbeats 800000

include replay selected in
theorem scalar (event : K → Prop) (bound : ℕ)
    (count : (univ.filter event).card ≤ bound) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel 1 phase other).elim False (fun v => event (v 0))} ≤
        (bound : ENNReal) / WhirParameters.goldExt4Size := by
  refine (eventual step replay world phase selected (fun _ => 0) 1 _).trans ?_
  rw [SampleableType.prEvent_uniformSample,Fintype.card_fun,Fintype.card_fin,pow_one,card]
  apply ENNReal.div_le_div_right
  exact_mod_cast (singleton_count event).trans count

include replay selected in
theorem step_bound {k N : ℕ} (xs : Fin N → Block K k) (nz : ∀ i j, xs i j ≠ 0)
    (v w : Fin N → Block K (k+1)) (sent honest : K[X]) (different : sent ≠ honest)
    (d : ℕ) (ds : sent.natDegree ≤ d) (dh : honest.natDegree ≤ d) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel 1 phase other).elim False (fun a =>
        sent.eval (a 0) = honest.eval (a 0) ∨ collapse xs v w (a 0))} ≤
        ((d+N : ℕ) : ENNReal) / WhirParameters.goldExt4Size := by
  apply scalar step replay world phase selected
    (fun α => sent.eval α = honest.eval α ∨ collapse xs v w α)
  exact combined (dec := fun _ => Classical.propDecidable _) two xs nz v w sent honest different d ds dh

/-- Coefficients in the order of pcs/src/whir.rs SumcheckPoly. -/
structure Message (T : Type) where
  c0 : T
  c1 : T
  c2 : T

namespace Message
variable {T : Type} [Field T]
def atPoint (m : Message T) (x : T) := m.c0 + x * (m.c1 + x * m.c2)
def boolean (m : Message T) := m.c0 + m.c0 + m.c1 + m.c2
def poly (m : Message T) : T[X] := C m.c0 + X * (C m.c1 + X * C m.c2)

theorem eval (m : Message T) (x : T) : m.poly.eval x = m.atPoint x := by
  simp only [poly,atPoint,eval_add,eval_mul,eval_C,eval_X]

theorem sum (m : Message T) : m.poly.eval 0 + m.poly.eval 1 = m.boolean := by
  rw [eval,eval]
  unfold atPoint boolean
  ring

theorem degree (m : Message T) : m.poly.natDegree ≤ 2 := by
  unfold poly
  compute_degree!

theorem distinct (m honest : Message T) (claim : T) (checked : m.boolean = claim)
    (falseClaim : claim ≠ honest.boolean) : m.poly ≠ honest.poly := by
  intro e
  apply falseClaim
  rw [← checked, ← sum, ← sum, e]
end Message

include replay selected in
theorem checked_step {k N : ℕ} (xs : Fin N → Block K k) (nz : ∀ i j, xs i j ≠ 0)
    (v w : Fin N → Block K (k+1)) (sent honest : Message K) (claim : K)
    (checked : sent.boolean = claim) (falseClaim : claim ≠ honest.boolean) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, (values fuel 1 phase other).elim False (fun a =>
        sent.atPoint (a 0) = honest.atPoint (a 0) ∨ collapse xs v w (a 0))} ≤
        ((2+N : ℕ) : ENNReal) / WhirParameters.goldExt4Size := by
  simpa only [Message.eval] using step_bound step replay world phase selected xs nz v w
    sent.poly honest.poly (sent.distinct honest claim checked falseClaim) 2 sent.degree honest.degree

open OracleHistoryCharge ObservationReplay WhirJointQueries

/-- The candidate messages, live blocks and byte stream are picked
from the execution prefix. The number and size of blocks may vary. -/
structure Attempt where
  source : FieldPhase
  k : ℕ
  N : ℕ
  xs : Fin N → Block K k
  v : Fin N → Block K (k+1)
  w : Fin N → Block K (k+1)
  sent : Message K
  honest : Message K
  claim : K

def Attempt.bad (a : Attempt) (u : World) : Prop :=
  ∃ fuel, (values fuel 1 a.source u).elim False (fun α =>
    (a.claim ≠ a.honest.boolean ∧ a.sent.atPoint (α 0) = a.honest.atPoint (α 0)) ∨
      collapse a.xs a.v a.w (α 0))

def Attempt.eligible (a : Attempt) (limit : ℕ) (h : Log (S ⊕ A)) : Prop :=
  CausalStreamExposure.firstRead step h = some a.source.pending.input ∧
  a.N ≤ limit ∧ (∀ i j, a.xs i j ≠ 0) ∧ a.sent.boolean = a.claim

def failure (limit : ℕ) (choose : Log (S ⊕ A) → Attempt) (h : Log (S ⊕ A)) (u : World) :=
  (choose h).eligible step limit h ∧ (choose h).bad u

include replay in
theorem attempt_bound (a : Attempt)
    (first : CausalStreamExposure.firstRead step (past world).run = some a.source.pending.input)
    (nz : ∀ i j, a.xs i j ≠ 0) (checked : a.sent.boolean = a.claim) :
    (law[|{other | (past other).run = (past world).run}]) {u | a.bad u} ≤
      ((2+a.N : ℕ) : ENNReal) / WhirParameters.goldExt4Size := by
  by_cases h : a.claim = a.honest.boolean
  · have bound := scalar step replay world a.source first (collapse a.xs a.v a.w) (2+a.N)
      ((collapse_card two a.xs nz a.v a.w).trans (Nat.le_add_left _ _))
    simpa only [Attempt.bad,h,ne_eq,not_true_eq_false,false_and,false_or] using bound
  · simpa only [Attempt.bad,ne_eq,h,not_false_eq_true,true_and] using checked_step step replay world a.source first
      a.xs nz a.v a.w a.sent a.honest a.claim checked h

include replay in
theorem adaptive (limit : ℕ) (choose : Log (S ⊕ A) → Attempt) :
    law {u | failure step limit choose (past u).run u} ≤
      ((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size := by
  let _inst := histories_countable replay
  let e := {u | failure step limit choose (past u).run u}
  let b := ((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size
  have localBound (h : Histories past) : law (fiber past h ∩ e) ≤ law (fiber past h) * b := by
    obtain ⟨h,u,rfl⟩ := h
    let a := choose (past u).run
    by_cases ok : a.eligible step limit (past u).run
    · obtain ⟨first,size,nz,checked⟩ := ok
      have sub : fiber past ⟨(past u).run,u,rfl⟩ ∩ e ⊆ fiber past ⟨(past u).run,u,rfl⟩ ∩ {x | a.bad x} := by
        rintro x ⟨same,hx⟩
        change (past x).run = (past u).run at same
        exact ⟨same,by simpa only [same,Set.mem_ofPred_eq] using hx.2⟩
      refine (measure_mono sub).trans ?_
      unfold fiber
      rw [← cond_mul_eq_inter (ObservationReplay.fiber_measurable replay u),mul_comm]
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine (attempt_bound step replay u a first nz checked).trans ?_
      apply ENNReal.div_le_div_right
      exact_mod_cast Nat.add_le_add_left size 2
    · have empty : fiber past ⟨(past u).run,u,rfl⟩ ∩ e = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨same,hx⟩
        change (past x).run = (past u).run at same
        exact ok (by simpa only [same] using hx.1)
      rw [empty, measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber past h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber past h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber past h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint past)
                    (OracleHistoryCharge.fiber_measurable replay), fibers_cover, measure_univ, one_mul]

theorem search (start : S) (q limit : ℕ) (choose : Fin q → Log (S ⊕ A) → Attempt) :
    law {u | ∃ i : Fin q, failure step limit (choose i)
      (OracleProgram.run (OracleMachine.take step i.val start) u).run u} ≤
      (q : ENNReal) * (((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size) := by
  let events := fun i : Fin q => {u | failure step limit (choose i)
      (OracleProgram.run (OracleMachine.take step i.val start) u).run u}
  have rate (i : Fin q) : law (events i) ≤
      ((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size :=
    adaptive step (OracleProgram.run_replay _) limit (choose i)
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law events).trans ?_)
  · rintro u ⟨i,hi⟩
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => rate i)

theorem numeric (limit : ℕ) (le : limit ≤ 2^19) :
    ((2+limit : ℕ) : ENNReal) / WhirParameters.goldExt4Size ≤ 1 / 2^236 := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm, ← mul_div_assoc,mul_one]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (Nat.mul_le_mul_right (2^236) (Nat.add_le_add_left le 2)).trans
    (show (2+2^19)*2^236 ≤ WhirParameters.goldExt4Size by decide +kernel)

open WhirParameters WhirClassicalRounds LiftWhirAndGkr

def Fits (sched : WhirSchedule) :=
  ∀ i : Fin sched.numRounds, indexBits sched i ≤ 19

theorem sizes : Fits round7Role0C128Schedule ∧ Fits step6Role2V13C128Schedule ∧
    Fits step6Role2V14C128Schedule ∧ Fits round7Aux4M15C128Schedule := by
  unfold Fits
  decide +kernel

theorem schedule_search (start : S) (q : ℕ) (choose : Fin q → Log (S ⊕ A) → Attempt)
    (sched : WhirSchedule) (fits : Fits sched) (r : Fin sched.numRounds) :
    law {u | ∃ i : Fin q, failure step (2^indexBits sched r) (choose i)
      (OracleProgram.run (OracleMachine.take step i.val start) u).run u} ≤
      (q : ENNReal) * (1 / 2^236) :=
  (search step start q _ choose).trans (mul_le_mul_of_nonneg_left
    (numeric _ (Nat.pow_le_pow_right (by decide) (fits r))) bot_le)

end
end FormalProof4FHE.HasteBoots.WhirGoldFour
