module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowGate
public import FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
import all FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk

@[expose] public section
/-! Both public output experiments use the circuit-size inequality checked
by preflight. Only the total number of commands remains an external limit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
open MeasureTheory
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirPbsAssignment (request)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (decode State collectState preflight)
open WhirHonestAdaptiveWire (select)
open WhirHonestAdaptivePlan (value cost)
open WhirGroundQueries (answer)
open WhirHonestInstalledRisk (Bad unpack)
open WhirHonestOuterTransfer (limit)
open WhirHonestRuleRisk (violation)
open WhirHonestSelectedVerifier (wrong)
open OracleProgram (Program)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def Loss (f : World → Fixed) : Set World := {w | w ∈ WhirPbsCase.wrong (request (assignment (f w)))}

private theorem check (c : WhirLogSelection.Case) (w : World)
    (ok : value (WhirStatement.verifier c) w ≠ none) : preflight c = true := by
  unfold WhirStatement.verifier at ok
  dsimp only at ok
  split at ok
  · assumption
  · exact (ok rfl).elim

private theorem size (st : State) (w : World) (f : Fixed)
    (eq : decode u recipes space fields st = f)
    (bad : w ∈ WhirPbsCase.wrong (request (assignment f))) :
    u.base.budget * u.base.n ≤ 2^140 := by
  have h := check (compiled f) w bad.2
  rw [← eq] at h
  unfold decode at h
  rw [WhirHonestQueryState.static_guard] at h
  exact ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d u.base.budget u.base.n).mp h).2.1

theorem bound (p : Program State) (q : ℕ) (hq : q ≤ 2^46)
    (guard : WhirHonestNonceScope.Guarded p)
    (le : ∀ w, cost p w + u.base.budget ≤ q)
    (f : World → Fixed) (same : ∀ w, decode u recipes space fields (answer p w) = f w) :
    law (Loss f) ≤ 1 / 2^81 := by
  rcases Set.eq_empty_or_nonempty (Loss f) with empty|⟨w,bad⟩
  · rw [empty,measure_empty]
    exact zero_le
  have hn := size u recipes space fields (answer p w) w (f w) (same w) bad
  have pass := (unpack u recipes space fields (answer p w) w (f w) (same w) bad).2
  obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.positive u _ _ w pass
  let _ := u.base.nz
  let sel := select u recipes space fields hl hr
  obtain ⟨e,se,he⟩ := WhirHonestWindowGate.sound u.base.pow18 u.base.d u.base.ctx q
    u.base.budget p sel guard hq u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr)
  refine (measure_mono ?_).trans (se.trans (WhirHonestWindowPrice.numeric _ _ _ _ hq hn))
  intro v loss
  obtain ⟨ne,ok⟩ := unpack u recipes space fields (answer p v) v (f v) (same v) loss
  obtain ⟨x,hit⟩ := WhirHonestOuterTransfer.state u recipes space fields hl hr (answer p v) v ok
  by_contra out
  exact ne (he v out (le v) x hit)

private theorem readBack (p : Program State) (pick : Program Fixed)
    (same : ∀ w, value pick w = decode u recipes space fields (value p w)) (w : World) :
    decode u recipes space fields (answer p w) = value pick w := (same w).symm

theorem outer (hq : limit u l ≤ 2^46) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 := by
  rw [WhirHonestRuleRisk.same]
  exact bound u recipes space fields (collectState u recipes space aux l fields) _ hq
    (WhirHonestNonceState.guarded u recipes space aux l fields)
    (fun w => Nat.add_le_add_right (WhirHonestOuterCost.collector l w u recipes space aux fields) _)
    (value (WhirHonestQuerySelector.program aux l u recipes space fields))
    (readBack u recipes space fields _ _ (WhirHonestRuleRisk.decoded u recipes space aux l fields))

open WhirHonestInstalledState (pre exactState guarded room)

theorem installed (hq : WhirHonestInstalledState.limit u l ≤ 2^46) :
    law (WhirHonestQueryRisk.violation aux l u recipes space fields) ≤ 1 / 2^81 := by
  exact bound u recipes space fields (pre u recipes space aux l fields) _ hq
    (guarded u recipes space aux l fields) (room u recipes space aux l fields)
    (fun w => WhirHonestQuerySelector.installed aux l u w
      (WhirHonestQuerySampling.selected u recipes space aux l fields w))
    (exactState u recipes space aux l fields)

theorem selector (hq : limit u l ≤ 2^46) :
    law (wrong (WhirHonestQuerySelector.program aux l u recipes space fields)) ≤ 1 / 2^81 := by
  rw [← WhirHonestRuleRisk.same]
  exact outer u recipes space aux l fields hq

theorem threshold (hq : limit u l ≤ 2^46) :
    let bad := WhirHonestQueryRisk.logs (WhirHonestQuerySelector.program aux l u recipes space fields)
    WhirHonestLogCount.count bad * 2^81 ≤ 256 ^ WhirHonestLogCount.width bad :=
  (WhirHonestQueryRisk.exact_test _ 81).mp (selector u recipes space aux l fields hq)

theorem early (h : WhirHonestParent.Early l) (hq : limit u l ≤ 2^46) :
    law (WhirHonestQueryRisk.violation aux l u recipes space fields) ≤ 1 / 2^81 := by
  apply installed u recipes space aux l fields
  unfold WhirHonestInstalledState.limit WhirHonestInstalledRoots.extra
  rw [ite_eq_left h,zero_add]
  exact hq

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
