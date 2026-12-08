module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost
open NativeGoldRelationVerification (Context program afterZero)
open NativeGoldSingleZeroVerifier (execute initial)
open ConstructedGoldPbsExternalKeySwitchProductZeroCost (calibratedProductShape product_shape zero_cost)
open ConstructedGoldPbsExternalKeySwitchProductOpenings
open ConstructedGoldPbsExternalKeySwitchBindingCost (Inputs)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalRadixCost (join)
open ClassicalGoldRoleBundle (Bundle parameters)
open OracleProgram (run)
open InputIndexedOracle (World)
noncomputable section

def zeroBytes (proof : NativeGoldRelationVerification.Proof) := (NativeGoldPackedZeroWire.instanceCodec.encode proof.zero).length

private theorem after_zero_logs {M : Type} (rel : Context) (p : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (single : NativeGoldPcsProgram.Scheduler M) (mem : M) (w : World) :
    let out := (run (afterZero rel p machine single mem) w).run
    out.2 = [] ∨ ∃ claim q parent,
      machine.inner.control = .finished [claim] ∧
      NativeGoldRelationTerminal.terminal machine.inner.state.transcript rel.shape claim rel.proof.values = some parent ∧
      NativeGoldPcsWire.fromPairs claim.query = some q ∧
      out.2 = (run (NativeGoldRelationOpenings.loop rel.tables q rel.fieldFuel single rel.workerFuel 0
        (NativeGoldRelationVerification.items rel) ⟨parent,mem,[]⟩) w).run.2 := by
  unfold afterZero
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact Or.inr ⟨_,_,_,by assumption,by assumption,by assumption,rfl⟩

/-- Complete key-product relation, measured on its real source-binding, algebra,
terminal and sequential PCS programs, for every early return or verification. -/
theorem relation_cost {M : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (b : Bundle) (i : Inputs b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) (w : World)
    (quota : (parameters b .finalInput).queries.val = 544)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (run (ConstructedGoldPbsExternalKeySwitchGate.program ctx single mem) w).run.1 = .ready prep)
    (ntt : NativeGoldPbsNttLoop.Progress M) (rel : Context) (built : NativeGoldKeySwitchPrefix.productContext ctx prep ntt = some rel) :
    let B := openingBytes rel.proof
    let cap := rel.parent.input.length+B+235907
    let full := (run (program rel single ntt.memory) w).run
    (∀ p machine claim query parent final, full.1 = .verification p machine claim query parent (.done final) →
      final.parent.input.length ≤ cap) ∧
      (¬Slow full.2 w → full.2.length ≤ 5*B+4362 ∧ observationWork full.2 ≤ 270000*(cap+14000)+180000*zeroBytes rel.proof+5*B) := by
  intro B cap full
  have digits := ((ConstructedGoldPbsExternalKeySwitchGate.gate_cost ctx b i w single quiet mem quota).1 prep ready).2.1
  have shape : rel.shape = calibratedProductShape := Option.some.inj
    ((NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ built).1.symm.trans (product_shape ctx.input prep.bound.digits digits b i))
  have roles := source_roles ctx b i single mem w prep ready ntt rel built
  constructor
  · intro p machine claim query parent final ok
    obtain ⟨before,begun,computed,finished,terminal,converted,opened⟩ :=
      NativeGoldRelationVerification.program_origin _ _ _ _ _ _ _ _ _ _ ok
    rw [computed] at finished terminal
    have price := (opening_cost rel b w shape roles quota single quiet ntt.memory before p begun claim query parent finished terminal converted).1
    rw [opened] at price
    exact price
  · intro safe
    let front := (run (preflight rel) w).run
    have pre := preflight_cost rel b w shape roles
    change front.2.length ≤ 27 ∧ observationWork front.2 ≤ 13851 at pre
    cases initialized : front.1 with
    | mk before status =>
      cases status with
      | none =>
        have empty : full.2 = front.2 := by
          simp only [full,program,OracleProgram.run_bind,ObservationReplay.run_bind]
          change front.2++_ = front.2
          rw [initialized]; exact List.append_nil _
        rw [empty]; exact ⟨by omega,by omega⟩
      | some p =>
        let alg := execute rel.shape rel.proof.zero rel.zeroFuel (initial p.parent rel.shape rel.proof.zero) w
        let tail := (run (afterZero rel p alg.1 single ntt.memory) w).run
        have logs : full.2 = front.2++(alg.2++tail.2) := by
          simp only [full,program,OracleProgram.run_bind,ObservationReplay.run_bind]
          change front.2++_ = _
          rw [initialized]
          simp only [NativeGoldRelationVerification.continueProgram,OracleProgram.run_bind,ObservationReplay.run_bind,
            NativeGoldSingleZeroVerifier.run_steps,alg,tail]
        rw [logs] at safe
        have right := safe_of_subset safe (List.subset_append_right ..)
        have later := safe_of_subset right (List.subset_append_right ..)
        have price := zero_cost ctx b i prep digits ntt rel built p.parent w
        simp only [NativeGoldSingleZeroVerifier.run_steps] at price
        have core := price (safe_of_subset right (List.subset_append_left ..))
        change alg.2.length ≤ 3957 ∧ observationWork alg.2 ≤ 3957*(p.parent.input.length+45*(zeroBytes rel.proof+296)+166) at core
        have parent := preflight_growth rel w shape before p initialized
        have rest : tail.2.length ≤ 5*B+378 ∧ observationWork tail.2 ≤ 265788*cap+5*B := by
          rcases after_zero_logs rel p alg.1 single ntt.memory w with empty | ⟨claim,q,term,finished,terminal,converted,booked⟩
          · change tail.2 = [] at empty; rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
          · change tail.2 = _ at booked
            rw [booked] at later ⊢
            exact (opening_cost rel b w shape roles quota single quiet ntt.memory before p initialized claim q term finished terminal converted).2 later
        rw [logs,List.length_append,List.length_append,join,join]
        dsimp only [cap] at *
        exact ⟨by omega,by omega⟩

/-- The continuation after the last transform can stop while constructing the
product context. Successful construction invokes the same native relation. -/
theorem after_ntt_cost {M : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (b : Bundle) (i : Inputs b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) (w : World)
    (quota : (parameters b .finalInput).queries.val = 544)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (run (ConstructedGoldPbsExternalKeySwitchGate.program ctx single mem) w).run.1 = .ready prep)
    (ntt : NativeGoldPbsNttLoop.Progress M) :
    let B := openingBytes ctx.input.proof.product
    let cap := ntt.parent.input.length+B+235907
    let full := (run (NativeGoldKeySwitchPrefix.afterNTT ctx prep single (.done ntt)) w).run
    (∀ prod : NativeGoldKeySwitchProgram.Product M, full.1 = prod.outcome → prod.progress.parent.input.length ≤ cap) ∧
      (¬Slow full.2 w → full.2.length ≤ 5*B+4362 ∧ observationWork full.2 ≤ 270000*(cap+14000)+180000*zeroBytes ctx.input.proof.product+5*B) := by
  intro B cap full
  dsimp only [full,NativeGoldKeySwitchPrefix.afterNTT]
  cases built : NativeGoldKeySwitchPrefix.productContext ctx prep ntt with
  | none =>
    constructor
    · intro prod eq; cases eq
    · intro _; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some rel =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    have price := relation_cost ctx b i single quiet mem w quota prep ready ntt rel built
    have facts := (NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ built).2.2
    dsimp only at price; rw [facts.1,facts.2] at price
    refine ⟨?_,price.2⟩
    intro prod eq
    have same := NativeGoldKeySwitchPrefix.Outcome.verification.inj eq
    exact price.1 _ _ _ _ _ _ same.2.2.2

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost
