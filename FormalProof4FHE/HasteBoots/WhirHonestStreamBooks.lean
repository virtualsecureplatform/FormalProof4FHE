module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamCapture
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRegistry
import all FormalProof4FHE.HasteBoots.WhirHonestOuterCost

@[expose] public section
/-! Recover the registered tables after the installed commitment pass. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamBooks
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer)
open WhirLiftFreeze (Source)
open WhirHonestWidePrice (ceiling)
open WhirHonestAdaptivePBS (verified)
open WhirHonestWideRegistry (joint)
open WhirHonestInstalledState (pre)
open WhirHonestStreamCapture (Fits)
open WhirHonestAdaptivePlan (cost charge)
noncomputable section

open WhirFixedAssignment (Fixed compiled)
open WhirHonestAdaptiveWire (select)
open WhirHonestWireBinding (primary)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirHonestQueryPhases (read)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

private theorem costOf {A B : Type} (p : OracleProgram.Program A) (f : A → OracleProgram.Program B)
    (w : World) (t : ℕ) (right : ∀ a, cost (f a) w = t) :
    cost (WhirHonestPhaseReplay.collect p f) w = cost p w + t := by
  rw [WhirHonestPhaseReplay.collect,charge,charge,right]
  rfl

private theorem compare {A : Type} (p r : OracleProgram.Program A) (w : World)
    (le : cost p w ≤ cost r w) :
    (WhirLifetimeSearch.path p w).length ≤ (WhirLifetimeSearch.path r w).length := le

theorem shorter (w : World) :
    (WhirLifetimeSearch.path (collectState u recipes space aux l fields) w).length ≤
      (WhirLifetimeSearch.path (pre u recipes space aux l fields) w).length := by
  apply compare
  unfold collectState pre
  rw [costOf _ _ w (WhirHonestFourRoots.budget l) ?_,
    costOf _ _ w (WhirHonestInstalledRoots.extra l + WhirHonestFourRoots.budget l) ?_]
  · exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  all_goals
    intro t
    first
    | unfold WhirHonestQueryState.commit WhirHonestDrawRoots.schedule
      exact WhirHonestOuterCost.finalPass _ _ _ _ _
    | unfold WhirHonestInstalledPacket.commit WhirHonestInstalledPacket.roots
      exact (WhirHonestInstalledRoots.exactRun _ _ _ _ _ _ w).2

variable {gl gr rl rr : ℕ}
    (left : Source u.base.br gl rl 18 228 19 1) (right : Source u.base.ks gr rr 18 228 19 1)

theorem state (cap : ℕ) (hq : u.base.budget = ceiling) (hn : cap * u.base.n ≤ 2^140)
    (hL : gl ≤ 2^64) (hR : gr ≤ 2^64) :
    let _ := u.base.nz
    ∃ e : Set World, law e ≤ 1 / 2^120 + 3 / 2^81 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      verified u.base.pow18 u.base.d u.base.ctx u.base.budget (pre u recipes space aux l fields)
        (select u recipes space fields posL posR) left right w := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := joint u.base.pow18 u.base.d u.base.ctx u.base.budget
    (pre u recipes space aux l fields)
    (select u recipes space fields posL posR) left right cap
    (WhirHonestInstalledState.guarded u recipes space aux l fields) (by rw [hq]; decide)
    (fun x => WhirHonestAdaptiveWire.aligned u posL posR (read u recipes space fields x.1) x.2)
  refine ⟨e,se.trans ?_,he⟩
  rw [hq]
  exact add_le_add (WhirHonestWideReserve.books _ _ hL hR)
    (le_trans le_self_add (WhirHonestWidePrice.precise _ _ _ hn))

open WhirRootRegistration (source)
open WhirTableInput (groups)
open WhirHonestAdaptiveRegistry (initial actual Entries transport equal)

def valid (w : World) (book : Digest → Entries u) :=
  let _ := u.base.nz
  verified u.base.pow18 u.base.d u.base.ctx u.base.budget (pre u recipes space aux l fields)
    (select u recipes space fields posL posR)
    (source (fun r => (book r).1) (fun p => groups u.base.left u.base.rl posL p.aux))
    (source (fun r => (book r).2) (fun p => groups u.base.right u.base.rr posR p.aux)) w

theorem aligned (cap : ℕ) (hq : u.base.budget = ceiling)
    (hn : cap * u.base.n ≤ 2^140)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e ≤ 1 / 2^120 + 3 / 2^81 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same (pre u recipes space aux l fields) w →
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (pre u recipes space aux l fields) w)) := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := state u recipes space aux l fields posL posR
    (source (fun r => (initial u recipes r).1) (fun p => groups u.base.left u.base.rl posL p.aux))
    (source (fun r => (initial u recipes r).2) (fun p => groups u.base.right u.base.rr posR p.aux))
    cap hq hn hl hr
  refine ⟨e,se,?_⟩
  intro w out fit same
  exact transport u.base.pow18 u.base.d u.base.ctx u.base.budget
    (pre u recipes space aux l fields) (select u recipes space fields posL posR)
    (groups u.base.left u.base.rl posL) (groups u.base.right u.base.rr posR)
    w (initial u recipes) (actual u recipes space fields) (equal u recipes space fields)
    (WhirHonestStreamCapture.bound u recipes space aux l fields posL posR w same) (he w out fit)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamBooks
