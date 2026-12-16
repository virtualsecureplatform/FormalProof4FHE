module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSource
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot

@[expose] public section
/-! Use the compiled registry itself in the adaptive extraction report. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRegistry
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirRootRegistration (Entry source root)
open WhirHonestAdaptiveEntry (books decoded)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptivePBS (verified)
open WhirHonestAdaptiveWire (select)
open WhirHonestQueryState (State collectState decode)
open WhirFixedAssignment (Fixed compiled)
open WhirGroundQueries (answer)
open WhirTableInput (groups)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptiveSource (transfer)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section



variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

abbrev Entries := Entry u.base.br u.base.rl × Entry u.base.ks u.base.rr

def initial (r : Digest) : Entries u := books (recipes r).base

set_option maxHeartbeats 1000000 in
def actual (st : State) (r : Digest) : Entries u :=
  books ((compiled (decode u recipes space fields st)).reg.template r)

def valid (w : World) (book : Digest → Entries u) :=
  let _ := u.base.nz
  verified u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
    (select u recipes space fields posL posR)
    (source (fun r => (book r).1) (fun p => groups u.base.left u.base.rl posL p.aux))
    (source (fun r => (book r).2) (fun p => groups u.base.right u.base.rr posR p.aux)) w

private theorem transport {br ks : WhirLookupRegistration.Setup} {index n m k gl gr rl rr : ℕ}
    [NeZero k] (pow18 : Bool) (pr ctx : Digest) (q : ℕ)
    (pre : OracleProgram.Program State) (choose : State → Selection br ks index n m k)
    (lg : Digest → WhirLiftCache.Groups gl rl) (rg : Digest → WhirLiftCache.Groups gr rr)
    (w : World) (f : Digest → Entry br rl × Entry ks rr)
    (g : State → Digest → Entry br rl × Entry ks rr)
    (eq : ∀ st r, g st r = f (st.1.1 0))
    (bound : WhirHonestAdaptiveRoot.Bound pow18 pr ctx q pre choose w)
    (ok : verified pow18 pr ctx q pre choose
      (source (fun r => (f r).1) (fun p => lg p.aux))
      (source (fun r => (f r).2) (fun p => rg p.aux)) w) :
    verified pow18 pr ctx q pre choose
      (source (fun r => (g (answer pre w) r).1) (fun p => lg p.aux))
      (source (fun r => (g (answer pre w) r).2) (fun p => rg p.aux)) w := by
  intro a p o hit
  obtain ⟨report,rounds⟩ := ok a p o hit
  have same := (congrArg f (bound a p o hit)).trans (eq (answer pre w) (root a)).symm
  exact ⟨transfer (l := fun r => (f r).1) (r := fun r => (f r).2)
    (l' := fun r => (g (answer pre w) r).1) (r' := fun r => (g (answer pre w) r).2)
    (lg := lg) (rg := rg) (congrArg Prod.fst same) (congrArg Prod.snd same) report,rounds⟩

set_option maxHeartbeats 800000 in
private theorem equal (st : State) (r : Digest) :
    actual u recipes space fields st r = initial u recipes (st.1.1 0) :=
  decoded u recipes space fields st r

theorem aligned (hq : u.base.budget ≤ 2^46)
    (hn : u.base.budget * u.base.n ≤ 2^140)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e, WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveWire.state u recipes space aux l fields posL posR
    (source (fun r => (initial u recipes r).1) (fun p => groups u.base.left u.base.rl posL p.aux))
    (source (fun r => (initial u recipes r).2) (fun p => groups u.base.right u.base.rr posR p.aux))
    hq hn hl hr
  refine ⟨e,se,?_⟩
  intro w out same
  exact transport u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    (groups u.base.left u.base.rl posL) (groups u.base.right u.base.rr posR)
    w (initial u recipes) (actual u recipes space fields) (equal u recipes space fields)
    (WhirHonestAdaptiveRoot.ofSame aux l u recipes space fields w posL posR same) (he w out)

theorem state (first : FirstOnly l) (hq : u.base.budget ≤ 2^46)
    (hn : u.base.budget * u.base.n ≤ 2^140)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields posL posR hq hn hl hr
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRegistry
