module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarLoss
public import FormalProof4FHE.HasteBoots.WhirSharedMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarSearch
open InputIndexedOracle NativeTranscript OracleMachine WhirJointQueries WhirGoldFour
open WhirSharedMachine WhirParameters OracleHistoryCharge ObservationReplay
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open TypedFieldRequest (scalarValue scalarPhase)
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

open WhirRowSearch (streamKey source)
open WhirGateFailure (Exhausted)
open WhirHonestScalarLoss (loss posterior)

open NativeFieldVectorProgram in
private theorem sameProgram (fuel count : ℕ) (a b : FieldPhase)
    (key : a.pending.input = b.pending.input) (offset : a.consumed.length = b.consumed.length) :
    program goldilocksModulus fuel count a = program goldilocksModulus fuel count b := by
  induction fuel generalizing count a b with
  | zero => cases count <;> rfl
  | succ fuel ih =>
    cases count with
    | zero => rfl
    | succ n =>
      simp only [program,key,offset]
      congr 1
      funext raw
      have off : (nextPhase a raw).consumed.length = (nextPhase b raw).consumed.length := by
        simp [nextPhase,offset]
      rw [ih n (nextPhase a raw) (nextPhase b raw) key off,ih (n+1) (nextPhase a raw) (nextPhase b raw) key off]

theorem sameStream (pr : Digest) (fuel : ℕ) (x : World) {a b p q : Input}
    (key : streamKey pr a p = streamKey pr b q) :
    Exhausted pr fuel x a p ↔ Exhausted pr fuel x b q := by
  rw [WhirHonestScalarLoss.missing,WhirHonestScalarLoss.missing]
  simp only [values,NativeFieldVectorLaw.program_values,
    sameProgram fuel (1*4) (source pr a p) (source pr b q) key rfl]

variable {S A : Type} (step : S → Command S A) (s : S)
    (profile : Digest) (fuel : ℕ)

def hitAt (i : ℕ) : Set World := {u | ∃ tag pre,
  first step (history step i s u) = some (streamKey profile tag pre) ∧
  Exhausted profile fuel u tag pre}

theorem charge (i : ℕ) :
    law (hitAt step s profile fuel i) ≤ loss fuel := by
  let past := OracleProgram.run (take (compile step) i (s,[]))
  have replay : Replayable past := OracleProgram.run_replay _
  let _inst := histories_countable replay
  let e := hitAt step s profile fuel i
  let b := loss fuel
  have localBound (h : Histories past) : law (fiber past h ∩ e) ≤ law (fiber past h) * b := by
    obtain ⟨h,u,rfl⟩ := h
    let request := fun x => CausalStreamExposure.firstRead (compile step) (past x).run
    have sameFirst (x) : request x = first step (history step i s x) := by
      unfold request past
      rw [simulation,first_eq]
    by_cases found : ∃ tag pre, request u = some (streamKey profile tag pre)
    · obtain ⟨tag,pre,sel⟩ := found
      have sub : fiber past ⟨(past u).run,u,rfl⟩ ∩ e ⊆ fiber past ⟨(past u).run,u,rfl⟩ ∩
          {x | Exhausted profile fuel x tag pre} := by
        rintro x ⟨same,t,p,hp,hz⟩
        refine ⟨same,?_⟩
        change (past x).run = (past u).run at same
        rw [← sameFirst] at hp
        unfold request at hp
        unfold request at sel
        rw [same,sel] at hp
        exact (sameStream profile fuel x (Option.some.inj hp)).mpr hz
      refine (measure_mono sub).trans ?_
      unfold fiber
      rw [← cond_mul_eq_inter (ObservationReplay.fiber_measurable replay u),mul_comm]
      rw [posterior (compile step) replay u profile fuel tag pre sel]
    · have empty : fiber past ⟨(past u).run,u,rfl⟩ ∩ e = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨same,t,p,hp,_⟩
        change (past x).run = (past u).run at same
        rw [← sameFirst] at hp
        unfold request at hp
        rw [same] at hp
        exact found ⟨t,p,hp⟩
      rw [empty,measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber past h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber past h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber past h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint past)
                    (OracleHistoryCharge.fiber_measurable replay), fibers_cover, measure_univ, one_mul]

theorem search (q : ℕ) :
    law {u | ∃ tag pre, seen step (streamKey profile tag pre) q s u = true ∧
      Exhausted profile fuel u tag pre} ≤
      (q : ENNReal) * (loss fuel) := by
  let events := fun i : Fin q => hitAt step s profile fuel i
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law events).trans ?_)
  · rintro u ⟨tag,pre,seenKey,hz⟩
    obtain ⟨i,hi⟩ := first_observation step _ q s u seenKey
    exact Set.mem_iUnion.mpr ⟨i,tag,pre,hi,hz⟩
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin q => fun _ => charge step s profile fuel i)


end
end FormalProof4FHE.HasteBoots.WhirHonestScalarSearch
