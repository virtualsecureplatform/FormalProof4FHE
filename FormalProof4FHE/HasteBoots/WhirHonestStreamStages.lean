module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamBooks
import all FormalProof4FHE.HasteBoots.WhirHonestWideStages
import all FormalProof4FHE.HasteBoots.WhirHonestStageBudget
import all FormalProof4FHE.HasteBoots.WhirHonestWindowStages

@[expose] public section
/-! Transfer both stage and fold tests using the common job and the installed history length. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamStages
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestInstalledState (pre)
open WhirHonestStreamCapture (Fits)
open WhirHonestStreamBooks (valid shorter)
open WhirHonestAdaptiveRegistry (actual)
open WhirHonestStageBudget (configuration generator length)
open WhirHonestWindowStages (Routes pair)
open WhirHonestWidePrice (ceiling)
open WhirHonestWideStages (caches price)
open WhirHonestFoldCache (Safe)
open WhirOodBinding (Config)

variable {a : ℕ} (cfg : Config 15 2 13 106 a)

def stage (w : World) :=
  let _ := u.base.nz
  let pre := pre u recipes space aux l fields
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∀ x, (history (step u.base.k) u.base.budget joint w).1 = .inr (some x) →
    WhirHonestStageSelection.result u recipes space aux l fields (step u.base.k) joint u.base.budget u.base.d u.base.ctx
      u.base.index cfg posL posR w

private theorem same (c d : Config 15 2 13 106 a) (eq : c.w = d.w) :
    stage u recipes space aux l fields posL posR c = stage u recipes space aux l fields posL posR d := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

def fold (w : World) :=
  let _ := u.base.nz
  let pre := pre u recipes space aux l fields
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∀ x, (history (step u.base.k) u.base.budget joint w).1 = .inr (some x) →
    WhirHonestFoldSelection.result u recipes space aux l fields (step u.base.k) joint u.base.budget u.base.d u.base.ctx
      u.base.index cfg w

private theorem sameFold (c d : Config 15 2 13 106 a) (eq : c.w = d.w) :
    fold u recipes space aux l fields posL posR c = fold u recipes space aux l fields posL posR d := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

def Protected (w : World) :=
  let _ := u.base.nz
  valid u recipes space aux l fields posL posR w
      (actual u recipes space fields (answer (pre u recipes space aux l fields) w)) ∧
  stage u recipes space aux l fields posL posR
      (configuration u recipes space fields posL posR (answer (pre u recipes space aux l fields) w)) w ∧
  fold u recipes space aux l fields posL posR
      (configuration u recipes space fields posL posR (answer (pre u recipes space aux l fields) w)) w ∧
  Safe (step u.base.k) (program u.base.pow18 u.base.d u.base.ctx u.base.budget
    (pre u recipes space aux l fields) (select u recipes space fields posL posR))
    u.base.budget u.base.d u.base.ctx w

theorem protectedRun (cap : ℕ) (routes : Routes u) (hq : u.base.budget = ceiling)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    let _ := u.base.nz
    let pre := pre u recipes space aux l fields
    let sel := select u recipes space fields posL posR
    let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    ∃ e : Set World, law e ≤ 3 / 2^81 + 1 / 2^82 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same pre w →
      Protected u recipes space aux l fields posL posR w ∧
      WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w := by
  intro inst pre sel joint
  let q := u.base.budget
  let seed := answer pre (fun _ => 0)
  let ref := configuration u recipes space fields posL posR
  obtain ⟨e,se,he⟩ := WhirHonestStreamBooks.aligned u recipes space aux l fields posL posR
    cap hq hn hl hr
  obtain ⟨f,sf,hf⟩ := pair u recipes space aux l fields posL posR
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index (ref seed) routes
    (by unfold q; rw [hq]; decide) hl hr
  obtain ⟨g,sg,hg⟩ := WhirHonestFoldSelection.pair u recipes space aux l fields
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index (ref seed)
  obtain ⟨c,sc,hc⟩ := caches (step u.base.k) joint q u.base.d u.base.ctx
  have ef := (measure_union_le e f).trans (add_le_add se (le_trans le_self_add sf))
  have efg := (measure_union_le (e ∪ f) g).trans (add_le_add ef sg)
  refine ⟨((e ∪ f) ∪ g) ∪ c, (measure_union_le _ _).trans
    ((add_le_add efg sc).trans (price q hq)),?_⟩
  intro w out fit root
  simp only [Set.mem_union,not_or] at out
  obtain ⟨fold,wire⟩ := hc w out.2
  refine ⟨⟨he w out.1.1.1 fit root,?_,?_,fold⟩,wire⟩
  · have eq := same u recipes space aux l fields posL posR (ref seed)
      (ref (answer pre w)) ((generator u recipes space fields posL posR seed).trans
        (generator u recipes space fields posL posR (answer pre w)).symm)
    refine (congrFun eq w).mp ?_
    intro x hit
    exact hf w out.1.1.2 ((shorter u recipes space aux l fields w).trans
      (length u.base.pow18 u.base.d u.base.ctx q pre sel w x hit))
  · have eq := sameFold u recipes space aux l fields posL posR (ref seed)
      (ref (answer pre w)) ((generator u recipes space fields posL posR seed).trans
        (generator u recipes space fields posL posR (answer pre w)).symm)
    refine (congrFun eq w).mp ?_
    intro x hit
    exact hg w out.1.2 ((shorter u recipes space aux l fields w).trans
      (length u.base.pow18 u.base.d u.base.ctx q pre sel w x hit))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamStages
