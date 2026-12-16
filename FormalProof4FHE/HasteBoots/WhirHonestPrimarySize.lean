module
public import FormalProof4FHE.HasteBoots.WhirHonestReceiptWindow

@[expose] public section
/-! Measure the original primary history separately and recover its exact share of the joint replay. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrimarySize
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (collectState decode State)
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost charge)
open WhirHonestWireIndex (room changeFixed changeCase)
open WhirHonestWireBinding (primary)
open WhirHonestWireLift (Passed)
open WhirHonestPrimaryRun (lengthAt FitsAt)
open WhirGroundQueries (answer)
open WhirLogSelection (Case)
noncomputable section

def size (c : Case) (w : World) :=
  if h : 0 < c.gl ∧ 0 < c.gr then cost (primary c h.1 h.2) w else 0

theorem measured (c : Case) (w : World) (hl : 0 < c.gl) (hr : 0 < c.gr) :
    size c w = cost (primary c hl hr) w := by
  rw [size,dite_eq_left ⟨hl,hr⟩]

theorem unchanged (q : ℕ) (c : Case) (w : World) :
    size (changeCase q c) w = size c w := by
  by_cases h : 0 < c.gl ∧ 0 < c.gr
  · rw [measured (changeCase q c) w h.1 h.2,measured c w h.1 h.2]
    exact congrArg (fun p => cost p w) (WhirHonestWireIndex.samePrimary q c h.1 h.2)
  · have no : ¬ (0 < (changeCase q c).gl ∧ 0 < (changeCase q c).gr) := h
    rw [size,dite_eq_right no,size,dite_eq_right h]

theorem stage (c : Case) (w : World) (ok : Passed c w) :
    7*c.rl ≤ size c w ∧ 7*c.rr ≤ size c w ∧ size c w ≤ c.budget := by
  let _ := c.nz
  obtain ⟨⟨a,p,o⟩,yes⟩ := Option.ne_none_iff_exists'.mp ok
  obtain ⟨lpass,rpass,hit,_,⟨left,right⟩,_⟩ := WhirPointwiseAudit.deterministic c.l c.z c.pow18 c.d c.budget
    c.fuel c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o yes
  have hl := (WhirTableInput.parsed c.left c.rl _ lpass).valid.nonempty
  have hr := (WhirTableInput.parsed c.right c.rr _ rpass).valid.nonempty
  rw [measured c w hl hr]
  have log := WhirHonestWireBinding.complete (primary c hl hr) c.budget w _ hit
  exact ⟨(WhirHonestWideStage.stage left).trans (congrArg List.length log).le,
    (WhirHonestWideStage.stage right).trans (congrArg List.length log).le,
    ((WhirPrefixCongruence.done _ _).mp hit).1⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def work (w : World) :=
  size (compiled (decode u recipes space fields (answer (collectState u recipes space aux l fields) w))) w

private theorem atState (st : State) (w : World)
    (ok : value (WhirHonestQueryRule.verify u
      (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w ≠ none) :
    let p := size (compiled (decode u recipes space fields st)) w
    7*u.base.rl ≤ p ∧ 7*u.base.rr ≤ p ∧ p ≤ u.base.budget :=
  stage (compiled (decode u recipes space fields st)) w
    (WhirHonestWireLift.inner u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w ok)

theorem bounds (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    7*u.base.rl ≤ work u recipes space aux l fields w ∧
    7*u.base.rr ≤ work u recipes space aux l fields w ∧
    work u recipes space aux l fields w ≤ u.base.budget := by
  unfold verifier at ok
  split at ok
  · rw [WhirHonestAdaptivePlan.result] at ok
    exact atState u recipes space fields (value (collectState u recipes space aux l fields) w) w ok
  · exact (ok rfl).elim

private theorem localCost (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr) (w : World) :
    let _ := c.nz
    cost (WhirHonestOuterRun.core c.pow18 c.d c.ctx c.budget
      (WhirHonestAdaptiveWire.wire c hl hr)) w = size c w :=
  (measured c w hl hr).symm

private theorem selected (z : WhirHonestQuerySchedule.Job u × World)
    (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World) :
    let _ := u.base.nz
    cost (WhirHonestOuterRun.core u.base.pow18 u.base.d u.base.ctx u.base.budget
      (WhirHonestAdaptiveWire.pick u hl hr z rs)) w =
    size (compiled (WhirHonestQueryState.finish u z rs)) w :=
  localCost (compiled (WhirHonestQueryState.finish u z rs)) hl hr w

private theorem compose {X : Type} {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ}
    [NeZero k] (pow18 : Bool) (pr ctx : Digest) (b : ℕ) (pre : OracleProgram.Program X)
    (choose : X → WhirHonestAdaptiveVerifier.Selection br ks index n m k) (w : World)
    (p : X → ℕ) (same : ∀ x, cost (WhirHonestOuterRun.core pow18 pr ctx b (choose x)) w = p x) :
    cost (WhirHonestAdaptiveVerifier.program pow18 pr ctx b pre choose) w =
      cost pre w + p (answer pre w) := by
  unfold WhirHonestAdaptiveVerifier.program
  rw [charge]
  exact congrArg (Nat.add _) (same (value pre w))

theorem splitCost (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) (w : World) :
    lengthAt u recipes space aux l fields hl hr w =
      cost (collectState u recipes space aux l fields) w + work u recipes space aux l fields w := by
  let _ := u.base.nz
  exact compose u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields)
    (WhirHonestAdaptiveWire.select u recipes space fields hl hr) w
    (fun st => size (compiled (decode u recipes space fields st)) w)
    (fun st => selected u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 hl hr w)

theorem invariant (q : ℕ) (w : World) :
    work (changeFixed q u) recipes (room q u recipes space) aux l fields w =
      work u recipes space aux l fields w := by
  unfold work
  rw [WhirHonestWirePrefix.samePrefix q u recipes space aux l fields,
    WhirHonestWireLift.decodedAt,unchanged]

theorem exact (q : ℕ) (w : World) (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    FitsAt u recipes space aux l fields q w ↔
      cost (collectState u recipes space aux l fields) w + work u recipes space aux l fields w ≤ q := by
  obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
  have eq := splitCost (changeFixed q u) recipes (room q u recipes space) aux l fields hl hr w
  rw [WhirHonestWirePrefix.samePrefix q u recipes space aux l fields,invariant u recipes space aux l fields q w] at eq
  exact ⟨fun h => eq ▸ h hl hr,fun h _ _ => eq.le.trans h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPrimarySize
