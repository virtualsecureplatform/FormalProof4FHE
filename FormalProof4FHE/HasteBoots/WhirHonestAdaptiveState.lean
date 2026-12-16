module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePBS

@[expose] public section
/-! Joint collection and PBS extraction at the calibrated parameters. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveState
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirLiftFreeze (Source)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePBS (verified checked price comparison loss)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {br ks : Setup} {index n m k gl gr rl rr h t : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ)

theorem reserve (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    price q n gl gr 19 1 (if pow18 then 18 else 17) + (q : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 :=
  (add_le_add (comparison ..) le_rfl).trans
    (WhirCausalVerifier.withStages q _ (by split <;> decide) hq hn hl hr)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (select : State → Selection br ks index n m k)
    (left : Source br gl rl h t 19 1) (right : Source ks gr rr h t 19 1)

theorem state (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    ∃ e : Set World, law e + (q : ENNReal) * (1 / 2^133) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      verified pow18 pr ctx q (collectState u recipes space aux l fields)
        (fun x => checked pr (select x)) left right w := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptivePBS.localMachine pow18 pr ctx q _ select left right
    (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  exact ⟨e,(add_le_add se le_rfl).trans (reserve pow18 q hq hn hl hr),he⟩

theorem original (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    let pre := collectState u recipes space aux l fields
    ∃ e : Set World, law e ≤ 1 / 2^81 + law (loss pow18 pr ctx q pre select) ∧ ∀ w ∉ e,
      verified pow18 pr ctx q pre select left right w := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptivePBS.original pow18 pr ctx q _ select left right
    (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  exact ⟨e,se.trans (add_le_add (le_trans le_self_add (reserve pow18 q hq hn hl hr)) le_rfl),he⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveState
