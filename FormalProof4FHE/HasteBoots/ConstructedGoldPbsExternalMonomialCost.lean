module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialOpeningCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialCost
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldMonomialPreparation (Context Start)
open NativeGoldMonomialProgram (Work)
open ConstructedGoldPbsExternalMonomialPreparationCost (Inputs ntt_cost preparation_cost)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRadixCost (join)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def nttBytes (ctx : Context) := (ctx.proof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
def openingBytes (ctx : Context) := (ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
  (ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length
def zeroBytes (ctx : Context) := (NativeGoldPackedZeroWire.instanceCodec.encode ctx.proof.product).length

private theorem after_zero_logs {M : Type} (ctx : Context) (start : Start) (ntt : NativeGoldPbsNttLoop.Progress M)
    (machine : NativeGoldSingleZeroVerifier.Machine) (single : NativeGoldPcsProgram.Scheduler M) (w : World) :
    let out := (run (NativeGoldMonomialProgram.afterZero ctx start ntt machine single) w).run
    out.2 = [] ∨ ∃ work result, out.1 = .verification work result ∧
      out.2 = (run (NativeGoldMonomialProgram.openings ctx work single) w).run.2 := by
  unfold NativeGoldMonomialProgram.afterZero
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact Or.inr ⟨_,_,rfl,rfl⟩

/-- The complete native-shaped monomial call. Count and volume cover a stop at
any guard, either transform, the product ZeroCheck, and either final opening. -/
theorem monomial_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (single : NativeGoldPcsProgram.Scheduler M) (mem : M)
    (profile : (parameters b .coefficients).queries.val = 544)
    (batchQuiet : ∀ p ws m w, (run (batch p ws m) w).run.2 = [])
    (singleQuiet : ∀ p ws m w, (run (single p ws m) w).run.2 = []) :
    let full := (run (NativeGoldMonomialProgram.program ctx batch single mem) w).run
    let B := nttBytes ctx+openingBytes ctx
    let cap := ctx.parent.input.length+B+183653
    ¬Slow full.2 w → full.2.length ≤ 5*B+4420 ∧
      observationWork full.2 ≤ 65000*(cap+90000)+180000*zeroBytes ctx+5*B ∧
      ∀ work final, full.1 = .verification work (.done final) → final.parent.input.length ≤ cap := by
  intro full B cap safe
  let prep := (run (NativeGoldMonomialPreparation.program ctx) w).run
  let rest := (run (NativeGoldMonomialProgram.afterPreparation ctx batch single mem prep.1) w).run
  have splitFull : full = (rest.1,prep.2++rest.2) := by
    simp only [full,NativeGoldMonomialProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,rest,prep]
  have hp := preparation_cost ctx b i w
  change prep.2.length ≤ 3 ∧ observationWork prep.2 ≤ 1539 at hp
  have trivialCase (stopped : rest.2 = []) (impossible : ∀ work final, rest.1 ≠ .verification work (.done final)) :
      full.2.length ≤ 5*B+4420 ∧ observationWork full.2 ≤ 65000*(cap+90000)+180000*zeroBytes ctx+5*B ∧
        ∀ work final, full.1 = .verification work (.done final) → final.parent.input.length ≤ cap := by
    rw [splitFull,stopped,List.append_nil]
    dsimp only
    exact ⟨by omega,by omega,fun work final same => (impossible work final same).elim⟩
  cases ready : prep.1 with
  | bindingRejected | countsRejected _ | shapeUnavailable _ =>
    apply trivialCase
    · dsimp only [rest]; rw [ready]; rfl
    · intro work final; dsimp only [rest]; rw [ready]; exact fun h => by contradiction
  | prepared start =>
    let nt := (run (NativeGoldMonomialPreparation.nttProgram ctx start batch mem) w).run
    let tail := (run (NativeGoldMonomialProgram.afterNTT ctx start single nt.1) w).run
    have splitRest : rest = (tail.1,nt.2++tail.2) := by
      dsimp only [rest]; rw [ready]
      simp only [NativeGoldMonomialProgram.afterPreparation,OracleProgram.run_bind,ObservationReplay.run_bind,tail,nt]
    have logs : full.2 = prep.2++(nt.2++tail.2) := by rw [splitFull,splitRest]
    have returned : full.1 = tail.1 := by rw [splitFull,splitRest]
    rw [logs] at safe
    have safeR := safe_of_subset safe (List.subset_append_right ..)
    have safeNT := safe_of_subset safeR (List.subset_append_left ..)
    have safeT := safe_of_subset safeR (List.subset_append_right ..)
    let L := ctx.parent.input.length+nttBytes ctx+133004
    have ntPrice := ntt_cost ctx b i w start ready batch mem profile batchQuiet safeNT
    change nt.2.length ≤ 5*nttBytes ctx+432 ∧ observationWork nt.2 ≤ 40000*(L+90000)+5*nttBytes ctx ∧
      (∀ final, nt.1 = .done final → final.parent.input.length ≤ L) at ntPrice
    have nle : nttBytes ctx ≤ B := Nat.le_add_right ..
    have lle : L ≤ cap := by dsimp only [L,cap,B]; omega
    cases nStatus : nt.1 with
    | stopped prior call res =>
      have noLog : tail.2 = [] := by dsimp only [tail]; rw [nStatus]; rfl
      rw [logs,noLog,List.append_nil,List.length_append,join]
      refine ⟨by omega,by omega,?_⟩
      intro work final same
      rw [returned] at same
      dsimp only [tail] at same
      rw [nStatus] at same
      contradiction
    | done ntt =>
      let shape := NativeGoldMonomialWire.productShape ctx.evaluations
      let alg := (run (NativeGoldSingleZeroVerifier.steps shape ctx.proof.product ctx.zeroFuel
        (NativeGoldSingleZeroVerifier.initial ntt.parent shape ctx.proof.product)) w).run
      let last := (run (NativeGoldMonomialProgram.afterZero ctx start ntt alg.1 single) w).run
      have splitTail : tail = (last.1,alg.2++last.2) := by
        dsimp only [tail]; rw [nStatus]
        simp only [NativeGoldMonomialProgram.afterNTT,OracleProgram.run_bind,ObservationReplay.run_bind,last,alg,shape]
      have original : full.1 = last.1 := by rw [returned,splitTail]
      have allLogs : full.2 = prep.2++(nt.2++(alg.2++last.2)) := by rw [logs,splitTail]
      have sz := ntPrice.2.2 ntt nStatus
      rw [splitTail] at safeT
      have safeA := safe_of_subset safeT (List.subset_append_left ..)
      have safeLast := safe_of_subset safeT (List.subset_append_right ..)
      have geo := ClassicalGoldRoleBundle.stage_geometry b .coefficients
      have zero := ConstructedGoldPbsExternalMonomialZeroCost.product_cost ctx.evaluations (i.evaluations ▸ geo.1)
        (i.evaluations ▸ geo.2.1) ctx.proof.product ntt.parent ctx.zeroFuel w
      have algCost := zero.2 safeA
      change alg.2.length ≤ 3957 ∧ observationWork alg.2 ≤ 3957*(ntt.parent.input.length+45*(zeroBytes ctx+296)+166) at algCost
      have opening (work : Work M) (res : NativeGoldRelationOpenings.Result M) (actual : last.1 = .verification work res) :=
        ConstructedGoldPbsExternalMonomialOpeningCost.opening_cost ctx b i w batch single mem work res (original.trans actual) profile singleQuiet
      have originNT (work : Work M) (res : NativeGoldRelationOpenings.Result M) (actual : last.1 = .verification work res) : work.ntt = ntt :=
        (NativeGoldMonomialProgram.afterZero_origin _ _ _ _ _ _ _ _ actual).2.1
      have finalParent (work : Work M) (final : NativeGoldRelationOpenings.Progress M) (actual : full.1 = .verification work (.done final)) :
          final.parent.input.length ≤ cap := by
        have atLast := original.symm.trans actual
        have price := (opening work _ atLast).1
        change final.parent.input.length ≤ work.ntt.parent.input.length+openingBytes ctx+50649 at price
        rw [originNT _ _ atLast] at price
        dsimp only [cap,B,L] at *
        omega
      have lastCost : last.2.length ≤ 5*openingBytes ctx+28 ∧ observationWork last.2 ≤ 19688*cap+5*openingBytes ctx := by
        rcases after_zero_logs ctx start ntt alg.1 single w with empty | ⟨work,res,atLast,eq⟩
        · change last.2 = [] at empty
          rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
        · change last.2 = _ at eq
          rw [eq] at safeLast ⊢
          obtain ⟨count,volume⟩ := (opening work res atLast).2 safeLast
          change observationWork _ ≤ 19688*(work.ntt.parent.input.length+openingBytes ctx+50649)+5*openingBytes ctx at volume
          rw [originNT _ _ atLast] at volume
          refine ⟨count,volume.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 19688 ?_) _)⟩
          dsimp only [cap,B,L] at *
          omega
      refine ⟨?_,?_,finalParent⟩
      · rw [allLogs]; simp only [List.length_append]; dsimp only [B]; omega
      · rw [allLogs]; simp only [join]; dsimp only [B] at *; omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialCost
