module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPrice
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRegistry

@[expose] public section
/-! Recover both registered table sources on the same adaptive history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontBooks
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestQueryState (State collectState decode)
open WhirFixedAssignment (Fixed compiled)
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
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNonceScope (Guarded Early)
open WhirHonestWireTrees (Good)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    {X : Type} (p : Program X) (f : X → Roots → Fields u.base.index u.base.k)
    (i : X → Bool)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)

open WhirHonestStreamFront

open WhirHonestStreamFrontRoot (fits rootAt)
open WhirHonestAdaptiveRegistry (Entries initial actual equal)
open WhirRootRegistration (source root)
open WhirTableInput (groups)
open WhirHonestStreamEightyPrice (Window)

def checked (w : World) (b : Digest → Entries u) :=
  let _ := u.base.nz
  WhirHonestAdaptivePBS.verified u.base.pow18 u.base.d u.base.ctx u.base.budget
    (front u recipes space aux l p f i) (choose u recipes space f hl hr)
    (source (fun r => (b r).1) (fun par => groups u.base.left u.base.rl hl par.aux))
    (source (fun r => (b r).2) (fun par => groups u.base.right u.base.rr hr par.aux)) w

def book (y : X × State) := actual u recipes space (f y.1) y.2

private theorem transfer (w : World)
    (same : let y := answer (front u recipes space aux l p f i) w
            (y.2.2 0).2 = y.2.1.1 0)
    (ok : checked u recipes space aux l p f i hl hr w (initial u recipes)) :
    checked u recipes space aux l p f i hl hr w (book u recipes space f (answer (front u recipes space aux l p f i) w)) := by
  let _ := u.base.nz
  let y := answer (front u recipes space aux l p f i) w
  let b := book u recipes space f y
  intro a t o hit
  obtain ⟨rep,rounds⟩ := ok a t o hit
  have h : root a = y.2.1.1 0 := (rootAt u recipes space aux l p f i hl hr w a t o hit).trans same
  have eq : initial u recipes (root a) = b (root a) :=
    (congrArg (initial u recipes) h).trans (equal u recipes space (f y.1) y.2 (root a)).symm
  exact ⟨WhirHonestAdaptiveSource.transfer
    (l := fun r => (initial u recipes r).1) (r := fun r => (initial u recipes r).2)
    (l' := fun r => (b r).1) (r' := fun r => (b r).2)
    (lg := groups u.base.left u.base.rl hl) (rg := groups u.base.right u.base.rr hr)
    (congrArg Prod.fst eq) (congrArg Prod.snd eq) rep,rounds⟩

theorem aligned (mode : Window) (hp : Guarded p) (cap : ℕ) (hq : u.base.budget = mode.size)
    (hn : cap * u.base.n ≤ 2^140) (gl : u.base.gl ≤ 2^64) (gr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e ≤ 1 / 2^120 + mode.registry ∧ ∀ w ∉ e,
      fits u recipes space aux l p f i hl hr cap w →
      let y := answer (front u recipes space aux l p f i) w
      (y.2.2 0).2 = y.2.1.1 0 →
      checked u recipes space aux l p f i hl hr w (book u recipes space f y) := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := WhirHonestWideRegistry.joint u.base.pow18 u.base.d u.base.ctx u.base.budget
    (front u recipes space aux l p f i) (choose u recipes space f hl hr)
    (source (fun r => (initial u recipes r).1) (fun par => groups u.base.left u.base.rl hl par.aux))
    (source (fun r => (initial u recipes r).2) (fun par => groups u.base.right u.base.rr hr par.aux))
    cap (guarded u recipes space aux l p f i hp) (by rw [hq]; cases mode <;> decide)
    (fun y => WhirHonestAdaptiveWire.aligned u hl hr (job u recipes space f y) y.2.2)
  refine ⟨e,se.trans ?_,?_⟩
  · rw [hq]
    cases mode with
    | standard =>
      exact add_le_add (WhirHonestStreamEightyPrice.books _ _ gl gr)
        (WhirHonestStreamEightyPrice.opening _ _ _ hn)
    | wide =>
      exact add_le_add (WhirHonestWideReserve.books _ _ gl gr)
        (le_trans le_self_add (WhirHonestWidePrice.precise _ _ _ hn))
  · intro w out fit y same
    exact transfer u recipes space aux l p f i hl hr w same (he w out fit)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontBooks
