module
public import FormalProof4FHE.HasteBoots.WhirHonestOuterRun
public import FormalProof4FHE.HasteBoots.WhirHonestJointState

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer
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

def limit := commands l u + budget l + u.base.budget

theorem inner (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair)
    (w : World) (ok : value (verify u z rs) w ≠ none) :
    let _ := u.base.nz
    ∃ v, (history (step u.base.k) u.base.budget
      (core u.base.pow18 u.base.d u.base.ctx u.base.budget (pick u posL posR z rs)) w).1 =
        .inr (some v) := by
  unfold verify value at ok
  rw [WhirLookupRegistration.monitored] at ok
  have yes : value (raw u z rs) w ≠ none := by
    intro h
    apply ok
    change erase (value (raw u z rs) w) = none
    rw [h]
    rfl
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp yes
  exact ⟨v,accepted (compiled (finish u z rs)) posL posR w v h⟩

private theorem state (st : WhirHonestQueryState.State) (w : World)
    (ok : value (verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w ≠ none) :
    let _ := u.base.nz
    ∃ v, (history (step u.base.k) u.base.budget
      (core u.base.pow18 u.base.d u.base.ctx u.base.budget (select u recipes space fields posL posR st)) w).1 =
        .inr (some v) :=
  inner u posL posR (WhirHonestQueryPhases.read u recipes space fields st.1) st.2 w ok

private theorem compose {X : Type} {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q limit : ℕ) (pre : OracleProgram.Program X)
    (choose : X → WhirHonestAdaptiveVerifier.Selection br ks index n m k)
    (check : X → OracleProgram.Program (Option Unit)) (w : World)
    (room : cost pre w + q ≤ limit)
    (pass : ∀ st, value (check st) w ≠ none →
      ∃ v, (history (step k) q (core pow18 pr ctx q (choose st)) w).1 = .inr (some v))
    (yes : value (OracleProgram.bind pre check) w ≠ none) :
    ∃ v, (history (step k) limit (program pow18 pr ctx limit pre choose) w).1 = .inr (some v) := by
  rw [result] at yes
  obtain ⟨v,hit⟩ := pass (value pre w) yes
  exact ⟨v,WhirHonestOuterRun.lift pow18 pr ctx q pre choose w v limit room hit⟩

theorem transfer (first : FirstOnly l) (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    let _ := u.base.nz
    ∃ v, (history (step u.base.k) (limit u l)
      (program u.base.pow18 u.base.d u.base.ctx (limit u l)
        (collectState u recipes space aux l fields)
        (select u recipes space fields posL posR)) w).1 = .inr (some v) := by
  let _ := u.base.nz
  unfold verifier at ok
  split at ok
  · exact compose u.base.pow18 u.base.d u.base.ctx u.base.budget (limit u l)
      (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
      (fun st => verify u (WhirHonestQueryPhases.read u recipes space fields st.1) st.2) w
      (Nat.add_le_add_right (WhirHonestJointState.collector u recipes space aux l fields first w) _)
      (fun st => state u recipes space fields posL posR st w) ok
  · exact (ok rfl).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestOuterTransfer
