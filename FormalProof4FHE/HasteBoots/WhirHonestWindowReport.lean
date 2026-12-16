module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowMatched
import all FormalProof4FHE.HasteBoots.WhirHonestWindowPrice
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRegistry

@[expose] public section
/-! Charge only the gate polynomial trials against the suffix cap. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowReport
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup before)
open WhirLiftTerminal (jobs)
open WhirTerminalMachine (Logged)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptiveVerifier (Selection program)
open WhirHonestAdaptiveReport (Gate Prepared prepared)
open WhirLiftFreeze (Source)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirCausalVerifier (budget Report RoundReport)
open WhirPreludeTrace (Good)
open WhirPreludeObserved (guardMode)
noncomputable section

variable {br ks : Setup} {index n m k gl gr rl rr h t b f : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program X)
    (choose : X → Selection br ks index n m k)
    (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)


open WhirHonestAdaptivePBS (verified)

def price (pow18 : Bool) (q cap n gl gr b f : ℕ) :=
  WhirHonestAdaptiveBooks.price q gl gr b f + WhirHonestWindowPrice.price pow18 q cap n

theorem reserve (cap : ℕ) (hq : q ≤ 2^46) (hn : cap * n ≤ 2^140)
    (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    price pow18 q cap n gl gr 19 1 + (q : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 := by
  refine le_trans ?_ (WhirHonestAdaptiveState.reserve pow18 (2^46) (n := 2^94)
    le_rfl (by decide) hl hr)
  refine add_le_add (add_le_add ?_ (add_le_add
    (WhirHonestWindowPrice.monotone q cap n hq hn) ?_)) (mul_le_mul' (Nat.cast_le.mpr hq) le_rfl)
  · unfold WhirHonestAdaptiveBooks.price WhirGkrBooks.risk WhirGkrBooks.freezeRisk
      WhirForkCache.budget WhirGkrTrials.risk WhirGkrTrials.cost WhirLiftFreeze.cost
      WhirSeedOrder.risk WhirCacheAgreement.risk
    gcongr
  · unfold WhirRoundChain.price WhirCausalQueries.cost
    exact min_le_min le_rfl (add_le_add (add_le_add le_rfl
      (mul_le_mul' (Nat.cast_le.mpr hq) le_rfl)) le_rfl)

theorem joint (cap : ℕ) (guarded : Guarded pre) (hq : q ≤ 2^46)
    (logged : ∀ x, let s := choose x
                   Logged pr s.fuel s.attempts s.mode (jobs s.stages)) :
    ∃ e : Set World, law e ≤ price pow18 q cap n gl gr b f ∧
      ∀ w ∉ e, WhirHonestWindowScalar.Fits pre q cap (step k) (program pow18 pr ctx q pre choose) w →
        verified pow18 pr ctx q pre choose left right w := by
  let joint := program pow18 pr ctx q pre choose
  let ref := (choose (answer pre (fun _ => 0))).stages
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveReport.simultaneous pow18 pr ctx q joint ref left right
    index (hq.trans (by decide))
  obtain ⟨f,sf,hf⟩ := WhirHonestAdaptiveOpening.machineWindow pow18 pr ctx q pre choose cap guarded hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro w out fit a p o done
  obtain ⟨gate,rounds⟩ := hf w (fun h => out (.inr h)) fit a p o done
  have old := prepared pow18 pr ctx q pre choose done
  have finish := he w (fun h => out (.inl h))
  exact ⟨finish _ (logged _) a p o old gate,rounds⟩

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
open WhirHonestWindowMatched (Fits)
open WhirHonestQueryPhases (read)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

variable {gl gr rl rr : ℕ}
    (left : Source u.base.br gl rl 18 228 19 1) (right : Source u.base.ks gr rr 18 228 19 1)

theorem state (cap : ℕ) (hq : u.base.budget ≤ 2^46) (hn : cap * u.base.n ≤ 2^140)
    (hL : gl ≤ 2^64) (hR : gr ≤ 2^64) :
    let _ := u.base.nz
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      verified u.base.pow18 u.base.d u.base.ctx u.base.budget (collectState u recipes space aux l fields)
        (select u recipes space fields posL posR) left right w := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := joint u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields)
    (select u recipes space fields posL posR) left right cap
    (WhirHonestNonceState.guarded u recipes space aux l fields) hq
    (fun x => WhirHonestAdaptiveWire.aligned u posL posR (read u recipes space fields x.1) x.2)
  refine ⟨e,(add_le_add se le_rfl).trans
    (reserve u.base.pow18 _ cap hq hn hL hR),he⟩

open WhirRootRegistration (source)
open WhirTableInput (groups)
open WhirHonestAdaptiveRegistry (initial actual valid transport equal)

theorem aligned (cap : ℕ) (hq : u.base.budget ≤ 2^46)
    (hn : cap * u.base.n ≤ 2^140)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) := by
  let _ := u.base.nz
  obtain ⟨e,se,he⟩ := state u recipes space aux l fields posL posR
    (source (fun r => (initial u recipes r).1) (fun p => groups u.base.left u.base.rl posL p.aux))
    (source (fun r => (initial u recipes r).2) (fun p => groups u.base.right u.base.rr posR p.aux))
    cap hq hn hl hr
  refine ⟨e,se,?_⟩
  intro w out fit same
  exact transport u.base.pow18 u.base.d u.base.ctx u.base.budget
    (collectState u recipes space aux l fields) (select u recipes space fields posL posR)
    (groups u.base.left u.base.rl posL) (groups u.base.right u.base.rr posR)
    w (initial u recipes) (actual u recipes space fields) (equal u recipes space fields)
    (WhirHonestAdaptiveRoot.ofSame aux l u recipes space fields w posL posR same) (he w out fit)

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowReport
