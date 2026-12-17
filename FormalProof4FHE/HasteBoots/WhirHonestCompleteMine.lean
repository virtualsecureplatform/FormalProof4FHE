module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteResponse
public import FormalProof4FHE.HasteBoots.WhirHonestEtaCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionLimit

@[expose] public section
/-! Track the actual bounded nonce search through the prover. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteMine
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestParent (Early Clean seed)
open WhirHonestHeader (Header finish complete exact_run)
open WhirHonestProver (throughEta start)
open WhirHonestEtaSelector (program limit budget hit)
open WhirHonestDrawHeader (Remaining)
open WhirHonestPostReplay (Small generated)
open WhirHonestPostRisk (commands schedule outside covered)
open WhirHonestStatement (Lookups)
open WhirPbsRelation (circuit)
open WhirGroundQueries (answer)
open WhirHonestEtaCompletion (risk)
open WhirHonestChain (Nonces)
open WhirSharedMachine (shared)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K)

def mine := schedule aux (program aux l c h a b d v)

def Ready (w : World) :=
  let p := finish aux l w c h a b d
  WhirRadixRows.Valid (circuit c p) a (WhirPbsWord.memory (circuit c p) a) ∧
  Lookups c p a b d ∧ Clean aux l w c a b d

def Produced (w : World) :=
  ∃ ns, answer (mine aux l c h a b d v) w = some ns ∧
    Small g 267 ns ∧ complete aux l w c h a b d v ns

private theorem mined (selector : WhirForkExecution.Check WhirHonestChain.Setup)
    (fuel cap : ℕ) (grind : g = 17 ∨ g = 18) (pos : 0 < fuel) :
    ∃ exc : Set World, law exc ≤ WhirHonestPostRisk.risk aux fuel (commands fuel cap g) ∧
      ∀ w ∉ exc, (OracleProgram.run selector (shared w)).run.2.length ≤ cap →
        ∀ x, answer selector w = some x → x.fuel = fuel →
          ∃ ns, answer (schedule aux selector) w = some ns ∧ Small g 267 ns ∧
            ¬ WhirHonestFailure.Rejected aux w x ns ∧ WhirHonestMining.Good g 267 w := by
  obtain ⟨exc,price,out⟩ := outside aux OracleProgramMachine.step (schedule aux selector)
    fuel (commands fuel cap g) grind
  refine ⟨exc,price,?_⟩
  rintro w good le x selected rfl
  obtain ⟨clear,mineOk⟩ := out w good x rfl
  obtain ⟨ns,found,rest⟩ := generated aux x 267 w _ pos clear mineOk
    (covered aux selector cap w x selected le)
  exact ⟨ns,(WhirHonestPrepare.success w selector
    (fun y => WhirHonestPostChain.program aux y 267) ns).mpr ⟨x,selected,found⟩,rest.1,rest.2,mineOk⟩

theorem sharedSearch (early : Early l) (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | Ready aux l c h a b d w ∧ ¬ (Produced aux l c h a b d v w ∧ WhirHonestMining.Good g 267 w)} ≤ risk aux l c := by
  let selector := program aux l c h a b d v
  have left := WhirHonestDrawHeader.all_nonces aux l c h a b d v early pos
  obtain ⟨exc,price,out⟩ := mined aux selector c.fuel (limit l c) grind pos
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add left price))
  rintro w ⟨⟨valid,lookup,clean⟩,bad⟩
  by_cases failed : w ∈ exc
  · exact .inr failed
  left
  let p := finish aux l w c h a b d
  let s := seed aux l w c a b d
  have full (ns : Nonces) := exact_run aux l w c h a b d v ns early valid lookup
  cases eq : answer (throughEta aux w c p a b d s v) w with
  | none =>
    refine ⟨⟨0,0,0,0⟩,(fun fo hx => by cases eq.symm.trans hx),fun draws => ?_⟩
    obtain ⟨f,o,tr,gen,_⟩ := (full _).mpr ⟨draws,clean⟩
    unfold WhirHonestProver.generate at gen
    rw [eq] at gen
    cases gen
  | some fo =>
    let setup := start c p a b d v fo.1 fo.2
    have selected : answer selector w = some setup := hit aux l c h a b d v w early fo eq
    obtain ⟨ns,run,small,passes,global⟩ := out w failed (budget aux l c h a b d v w early)
      setup selected rfl
    refine ⟨ns,?_,fun draws => bad ⟨⟨ns,run,small,(full ns).mpr ⟨draws,clean⟩⟩,global⟩⟩
    intro other hx
    cases Option.some.inj (eq.symm.trans hx)
    exact passes

theorem failure (early : Early l) (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | Ready aux l c h a b d w ∧ ¬ Produced aux l c h a b d v w} ≤ risk aux l c := by
  refine (measure_mono ?_).trans (sharedSearch aux l c h a b d v early grind pos)
  exact fun _ no => ⟨no.1,fun hit => no.2 hit.1⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteMine
