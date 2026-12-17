module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteChecked

@[expose] public section
/-! Recover the installed assignment and charge the actual transcript collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteCollect
open InputIndexedOracle NativeTranscript
open WhirHonestStreamDesign (Request prepare)
open WhirHonestGateTable (inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestQuerySelector (program installed bounded actual)
open WhirHonestQuerySampling (Sampled selected)
open WhirHonestQueryState (exact_state collectState decode)
open WhirHonestFixedSampling (commands)
open WhirHonestFourRoots (budget)
noncomputable section

variable (r : Request) (h : r.table.ready = true) (w : World)

abbrev base := inputs r.table h
abbrev chosen := selected (fixed (base r h)) (plans (base r h)) (space (base r h))
  r.advice.aux r.layout r.fields w
abbrev sampled := Sampled (fixed (base r h)) (plans (base r h))
  r.advice.aux r.layout r.fields w (chosen r h w)
abbrev picked := installed r.advice.aux r.layout (fixed (base r h)) w (chosen r h w)
def price := commands r.layout (fixed (base r h)) + budget r.layout

private theorem recover {A B : Type} (p : OracleProgram.Program A) (q : OracleProgram.Program B)
    (f : B → A) (eq : WhirHonestPhaseReplay.Records p q f) (u : World) :
    value p u = f (value q u) ∧ cost p u = cost q u :=
  ⟨congrArg Prod.fst (eq u),congrArg (fun x => x.2.length) (eq u)⟩

set_option maxHeartbeats 700000 in
theorem collector (first : FirstOnly r.layout) (mode : r.install = false) (hit : sampled r h w) :
    value (prepare r) w = some (picked r h w) ∧ cost (prepare r) w ≤ price r h := by
  let i := base r h
  let p := program r.advice.aux r.layout (fixed i) (plans i) (space i) r.fields
  let q := collectState (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields
  let f := decode (fixed i) (plans i) (space i) r.fields
  obtain ⟨same,calls⟩ := recover p q f
    (exact_state (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields) w
  have found : value p w = picked r h w :=
    actual r.advice.aux r.layout (fixed i) w (plans i) (space i) r.fields first hit
  have le : cost p w ≤ price r h :=
    (bounded r.advice.aux r.layout (fixed i) w (plans i) (space i) r.fields first).2.2
  simp only [prepare,WhirHonestGateVerifier.guard,dite_eq_left h,WhirHonestStreamDesign.collect,
    mode,Bool.false_eq_true,ite_false,result,charge]
  exact ⟨congrArg some (same.symm.trans found), (show cost q w + 0 ≤ price r h by rw [Nat.add_zero,← calls]; exact le)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteCollect
