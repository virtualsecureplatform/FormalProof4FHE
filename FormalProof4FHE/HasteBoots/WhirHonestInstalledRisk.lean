module
public import FormalProof4FHE.HasteBoots.WhirHonestInstalledState
import all FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer
import all FormalProof4FHE.HasteBoots.WhirHonestOuterRisk

@[expose] public section
/-! Transfer installed-package acceptance to the primary verifier on the same oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
open MeasureTheory
open WhirHonestInstalledState (limit pre room exactState guarded)
open WhirHonestOuterGate (price sound numeric)
open WhirHonestQueryRisk (violation)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots budget)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (decode State finish)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryRule (verifier verify erase raw)
open WhirHonestAdaptiveWire (pick select)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptivePlan (value cost result)
open WhirHonestFixedSampling (commands)
open WhirHonestOuterRun (core accepted)
open WhirSharedMachine (history)
open WhirRepresentative (step)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)


open WhirFixedAssignment (assignment)
open WhirPbsAssignment (request)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestQueryPhases (read)
open WhirGroundQueries (answer)
open OracleProgram (Program)

def Bad (p : Program State) := {w |
  let st := answer p w
  incorrect u ∧ value (verify u (read u recipes space fields st.1) st.2) w ≠ none}

private theorem checked (c : WhirLogSelection.Case) (w : World)
    (yes : value (WhirStatement.verifier c) w ≠ none) :
    value (WhirHonestOuterRun.raw c) w ≠ none := by
  unfold WhirStatement.verifier at yes
  dsimp only at yes
  split at yes
  · exact yes
  · exact (yes rfl).elim

private theorem passed (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (w : World) (yes : value (WhirStatement.verifier (compiled (finish u z rs))) w ≠ none) :
    value (verify u z rs) w ≠ none := by
  have ok : value (raw u z rs) w ≠ none := checked (compiled (finish u z rs)) w yes
  unfold verify value
  rw [WhirLookupRegistration.monitored]
  change erase (value (raw u z rs) w) ≠ none
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp ok
  rw [h]
  exact fun h => nomatch h

private theorem unpack (st : State) (w : World) (f : Fixed)
    (eq : decode u recipes space fields st = f)
    (bad : w ∈ WhirPbsCase.wrong (request (assignment f))) :
    incorrect u ∧ value (verify u (read u recipes space fields st.1) st.2) w ≠ none := by
  subst f
  have ne : incorrect (decode u recipes space fields st) := bad.1
  unfold incorrect at ne
  rw [WhirHonestQueryState.claim] at ne
  exact ⟨ne,passed u _ _ w bad.2⟩

private theorem transfer {X : Type} (p : Program State)
    (pick : World → X) (install : World → X → Fixed)
    (same : ∀ w, decode u recipes space fields (answer p w) = install w (pick w)) :
    {w | let j := pick w
         w ∈ WhirPbsCase.wrong (request (assignment (install w j)))} ⊆
      Bad u recipes space fields p := by
  intro w bad
  exact unpack u recipes space fields (answer p w) w (install w (pick w)) (same w) bad

theorem subset : violation aux l u recipes space fields ⊆
    Bad u recipes space fields (pre u recipes space aux l fields) :=
  transfer u recipes space fields (pre u recipes space aux l fields)
    (WhirHonestQuerySampling.selected u recipes space aux l fields)
    (WhirHonestQuerySelector.installed aux l u) (exactState u recipes space aux l fields)

private theorem bound (p : Program State) (q : ℕ) (hq : q ≤ 2^46)
    (guard : WhirHonestNonceScope.Guarded p)
    (le : ∀ w, cost p w + u.base.budget ≤ q) :
    law (Bad u recipes space fields p) ≤ price u.base.pow18 q u.base.n := by
  by_cases pos : 0 < u.base.gl ∧ 0 < u.base.gr
  · let _ := u.base.nz
    let sel := select u recipes space fields pos.1 pos.2
    obtain ⟨e,se,he⟩ := sound u.base.pow18 u.base.d u.base.ctx q p sel guard hq
      u.claim (WhirHonestAdaptiveOutput.installed u recipes space fields pos.1 pos.2)
    refine (measure_mono ?_).trans se
    rintro w ⟨ne,ok⟩
    obtain ⟨v,hit⟩ := WhirHonestOuterTransfer.state u recipes space fields pos.1 pos.2
      (answer p w) w ok
    by_contra out
    exact ne (he w out v (WhirHonestOuterRun.lift u.base.pow18 u.base.d u.base.ctx
      u.base.budget p sel w v q (le w) hit))
  · have empty : Bad u recipes space fields p = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun w bad =>
        pos (WhirHonestOuterRisk.positive u _ _ w bad.2)
    rw [empty,measure_empty]
    exact zero_le

theorem risk (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    law (violation aux l u recipes space fields) ≤ 1 / 2^81 :=
  (measure_mono (subset u recipes space aux l fields)).trans
    ((bound u recipes space fields (pre u recipes space aux l fields) (limit u l) hq
      (guarded u recipes space aux l fields) (room u recipes space aux l fields)).trans
        (numeric _ _ _ hq hn))

theorem early (h : WhirHonestParent.Early l)
    (hq : WhirHonestOuterTransfer.limit u l ≤ 2^46)
    (hn : WhirHonestOuterTransfer.limit u l * u.base.n ≤ 2^140) :
    law (violation aux l u recipes space fields) ≤ 1 / 2^81 := by
  have eq : limit u l = WhirHonestOuterTransfer.limit u l := by
    unfold limit WhirHonestInstalledRoots.extra WhirHonestOuterTransfer.limit
    rw [ite_eq_left h,zero_add]
  apply risk u recipes space aux l fields <;> rwa [eq]

end
end FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk
