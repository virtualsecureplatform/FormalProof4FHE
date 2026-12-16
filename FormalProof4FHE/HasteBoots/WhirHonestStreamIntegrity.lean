module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFoundation
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledGate
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk

@[expose] public section
/-! Carry the joint circuit witness through the two checked collectors. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamIntegrity
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestStreamProfile (Profile profile size window)
open WhirHonestStreamDesign (Request audit prepare capacity guarded collect)
open WhirHonestStreamRouting (allowed room program)
open WhirHonestStreamCache (keys)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamFoundation (failure)
open WhirHonestStreamCircuit (price)
open WhirHonestWideSelection (installed selector)
open WhirHonestGateTable (inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirLifetimeSearch (path)
open WhirHonestWidePrice (ceiling)
open WhirHonestStreamPrice (cap)
noncomputable section

def loss (p : Program (Option Fixed)) : Set World :=
  {w | ∃ f, value p w = some f ∧ w ∈ failure (compiled f)}

private theorem lift (r : Request) (p : Program Fixed) (w : World) (f : Fixed)
    (hit : value (WhirHonestSelectedVerifier.audit p) w = some f)
    (eq : value (prepare r) w = some (value p w)) :
    value (prepare r) w = some f := by
  rw [(WhirHonestStreamInstalledGate.accepted p w f hit).1,eq]

theorem prepared (r : Request) (w : World) (f : Fixed) (bad : value (audit r) w = some f) :
    value (prepare r) w = some f := by
  unfold audit installed selector WhirHonestGateVerifier.guard at bad
  by_cases h : r.table.ready = true
  · simp only [dite_eq_left h] at bad
    split at bad
    · rename_i e
      apply lift r _ w f bad
      simp only [prepare,WhirHonestGateVerifier.guard,dite_eq_left h,collect,
        ite_eq_left e,WhirHonestWindowCalls.pick,result]
      rfl
    · rename_i e
      apply lift r _ w f bad
      simp only [prepare,WhirHonestGateVerifier.guard,dite_eq_left h,collect,
        ite_eq_right e,result]
      exact congrArg some (WhirHonestRuleRisk.decoded (fixed (inputs r.table h))
        (plans (inputs r.table h)) (space (inputs r.table h)) r.advice.aux r.layout r.fields w).symm
  · simp only [dite_eq_right h,ite_self] at bad
    cases bad

variable {X : Type} (p : Program X) (route : X → Request) (r : Profile)

theorem priced (n q : ℕ) (fitsBudget : room n ≤ q) (hq : q ≤ 2^128) :
    law {w | allowed p route r n w ∧ w ∈ loss (program p route)} ≤
      price r.pow18 q (window r.n) r.n := by
  let runner := OracleProgram.bind p fun x => prepare (route x)
  refine (measure_mono ?_).trans
    (WhirHonestStreamFoundation.priced runner (Option.map compiled) r q hq)
  rintro w ⟨⟨ok,small,eq⟩,f,okAudit,bad⟩
  rw [program,result] at okAudit
  have hit := prepared _ w f okAudit
  obtain ⟨a,t,o,yes,_⟩ := (show w ∈ failure (compiled f) from bad)
  obtain ⟨same,le⟩ := capacity (route (value p w)) w f hit
    (Option.ne_none_iff_exists'.mpr ⟨(a,t,o),yes⟩)
  refine ⟨?_,compiled f,?_,same.trans eq,?_,bad⟩
  · intro o mem
    unfold runner path at mem
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.mem_append] at mem
    exact mem.elim (ok o) (guarded _ _ o)
  · unfold runner
    rw [result,hit]
    rfl
  · unfold runner path keys
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,List.map_append,List.toFinset_append]
    refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right small _)) _).trans ?_
    change n + (keys (path (prepare (route (value p w))) w)).card + (compiled f).budget ≤ q
    apply le_trans _ fitsBudget
    unfold room WhirHonestStreamPrice.cap
    unfold WhirHonestStreamPrice.cap at le
    omega

theorem standard :
    law {w | allowed p route r (2^29) w ∧ w ∈ loss (program p route)} ≤
      1 / 2^81 :=
  (priced p route r _ cap (by decide) (by decide)).trans
    (WhirHonestStreamPrice.withDelta _ _ _ (size _))

theorem extended :
    law {w | allowed p route r (2^47) w ∧ w ∈ loss (program p route)} ≤ 3 / 2^81 := by
  refine (priced p route r _ ceiling (by decide) (by decide)).trans
    ((add_le_add le_rfl ?_).trans (WhirHonestWidePrice.precise _ _ _ (size _)))
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ceiling]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamIntegrity
