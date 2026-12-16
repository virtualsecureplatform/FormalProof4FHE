module
public import FormalProof4FHE.HasteBoots.WhirHonestOuterGate
public import FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer

@[expose] public section
/-! Direct soundness for the fixed outer rule, uniformly over all
decoded states. Only the collector and the underlying machine are
needed to establish the public PBS output. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
open MeasureTheory
open WhirHonestOuterTransfer (limit transfer)
open WhirHonestOuterGate (price sound numeric)
open WhirHonestRuleRisk (violation)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (collectState finish preflight)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryRule (verifier verify erase raw)
open WhirHonestAdaptiveWire (pick select)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptivePlan (value cost result)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestFixedSampling (commands)
open WhirHonestOuterRun (core accepted)
open WhirSharedMachine (history)
open WhirRepresentative (step)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)


private theorem positive (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (w : World) (ok : value (verify u z rs) w ≠ none) : 0 < u.base.gl ∧ 0 < u.base.gr := by
  unfold verify value at ok
  rw [WhirLookupRegistration.monitored] at ok
  have yes : value (raw u z rs) w ≠ none := by
    intro h
    apply ok
    change erase (value (raw u z rs) w) = none
    rw [h]
    rfl
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp yes
  let c := compiled (finish u z rs)
  let _ := c.nz
  obtain ⟨a,b,_⟩ := (WhirInputAudit.accepted c.l c.z c.pow18 c.d c.budget c.fuel c.attempts
    c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w v).mp h
  exact ⟨a,b⟩

private theorem pass {X : Type} (pre : OracleProgram.Program X)
    (f : X → OracleProgram.Program (Option Unit)) (w : World)
    (pos : ∀ x, value (f x) w ≠ none → 0 < u.base.gl ∧ 0 < u.base.gr)
    (ok : value (OracleProgram.bind pre f) w ≠ none) : 0 < u.base.gl ∧ 0 < u.base.gr := by
  rw [result] at ok
  exact pos _ ok

theorem groups (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    0 < u.base.gl ∧ 0 < u.base.gr := by
  unfold verifier at ok
  split at ok
  · exact pass u (collectState u recipes space aux l fields)
      (fun st => verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w
      (fun st => positive u _ _ w) ok
  · exact (ok rfl).elim

theorem bound (first : FirstOnly l) (hq : limit u l ≤ 2^46) :
    law (violation u recipes space aux l fields) ≤ price u.base.pow18 (limit u l) u.base.n := by
  by_cases pos : 0 < u.base.gl ∧ 0 < u.base.gr
  · let _ := u.base.nz
    obtain ⟨e,se,he⟩ := sound u.base.pow18 u.base.d u.base.ctx (limit u l)
      (collectState u recipes space aux l fields) (select u recipes space fields pos.1 pos.2)
      (WhirHonestNonceState.guarded u recipes space aux l fields) hq
      u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields pos.1 pos.2)
    refine (measure_mono ?_).trans se
    rintro w ⟨ne,ok⟩
    obtain ⟨v,hit⟩ := transfer u recipes space aux l fields pos.1 pos.2 first w ok
    by_contra out
    exact ne (he w out v hit)
  · have empty : violation u recipes space aux l fields = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun w bad =>
        pos (groups u recipes space aux l fields w bad.2)
    rw [empty,measure_empty]
    exact zero_le

theorem risk (first : FirstOnly l) (hq : limit u l ≤ 2^46)
    (hn : limit u l * u.base.n ≤ 2^140) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 :=
  (bound u recipes space aux l fields first hq).trans (numeric _ _ _ hq hn)

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
