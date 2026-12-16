module
public import FormalProof4FHE.HasteBoots.WhirHonestJointSamples

@[expose] public section
/-! A single charge for state collection followed by the selected verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointState
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveRounds (start samples)
open WhirHonestJointPlan (Setup program selected joined)
open WhirHonestJointSamples (verified)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirSharedMachine (history)
open WhirRepresentative (step)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ)

theorem split (w : World) (out : Option (WhirForkVerifier.Result k)) :
    let tail := start (selected choose pr ctx q (answer pre w))
    (history (step k) q (program pre choose pr ctx q) w).1 = .inr out ↔
      cost pre w + cost tail w ≤ q ∧ value tail w = out := by
  let f := fun x => start (selected choose pr ctx q x)
  change (history (step k) q (OracleProgram.bind pre f) w).1 = .inr out ↔ _
  rw [WhirPrefixCongruence.done]
  exact and_congr (iff_of_eq (congrArg (· ≤ q) (charge pre f w)))
    (iff_of_eq (congrArg (· = out) (result pre f w)))

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q h : ℕ} (aux : Auxiliary S R Q h) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem charge_record {A B : Type} {p : Program A} {r : Program B} {d : B → A}
    (h : WhirHonestPhaseReplay.Records p r d) (w : World) {t : ℕ} (le : cost p w ≤ t) :
    cost r w ≤ t := by
  have eq : cost p w = cost r w := congrArg (fun z => z.2.length) (h w)
  exact eq.ge.trans le

theorem collector (first : FirstOnly l) (w : World) :
    cost (collectState u recipes space aux l fields) w ≤ commands l u + budget l := by
  exact charge_record (WhirHonestQueryState.exact_state u recipes space aux l fields) w
    (WhirHonestQuerySelector.bounded aux l u w recipes space fields first).2.2

variable (select : State → Setup n m k g)

theorem state (hq : q ≤ 2^46) :
    law {w | ¬ verified (collectState u recipes space aux l fields) select pr ctx q w} ≤
      1 / 2^(67+g) :=
  WhirHonestJointSamples.machine _ select pr ctx q
    (WhirHonestNonceState.domains u recipes space aux l fields) hq

/-- The verifier runs on the original tape. The sample witnesses refer to the
cache of the whole execution, including the collector's earlier reads. -/
def checks (w : World) :=
  let p := collectState u recipes space aux l fields
  let x := answer p w
  let v := selected select pr ctx q x
  let tail := start v
  commands l u + budget l + cost tail w ≤ q →
    ∀ a wire o, value tail w = some (a,wire,o) →
      ∃ tr, value (WhirRepresentative.run pr v.pub q v.fuel
        (WhirRepresentative.empty v.z) a wire o) w = some tr ∧
        samples (joined p select pr ctx q x) w a wire o tr

theorem suffix (first : FirstOnly l) (hq : q ≤ 2^46) :
    law {w | ¬ checks pr ctx q u recipes space aux l fields select w} ≤ 1 / 2^(67+g) := by
  refine (measure_mono ?_).trans (state pr ctx q u recipes space aux l fields select hq)
  intro w no good
  apply no
  intro room a wire o done
  let p := collectState u recipes space aux l fields
  have hit := (split p select pr ctx q w (some (a,wire,o))).mpr
    ⟨(Nat.add_le_add_right (collector u recipes space aux l fields first w) _).trans room,done⟩
  obtain ⟨tr,run,test⟩ := good a wire o hit
  exact ⟨tr,run.2,test⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestJointState
