module
public import FormalProof4FHE.HasteBoots.WhirHonestLiveMenu

@[expose] public section
/-! Observe bounded primary completion without testing claim correctness. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLiveCheck
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup monitor monitored)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost value result)
open WhirHonestAdaptiveClaims (completed)
open WhirHonestOuterRun (core)
open WhirHonestViewRisk (failure)
open WhirHonestViewScan (view guarded)
open WhirHonestLiveMenu (peak)
open WhirSharedMachine (shared)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (b : ℕ) (p : Program (Selection br ks index n m k))

def live : Set World := {w | ∃ a, completed pow18 pr ctx b (answer p w) w a}

def check := OracleProgram.bind p fun u =>
  monitor (core pow18 pr ctx b u) fun l v =>
    if l.length ≤ b then v.map (fun _ => u) else none

theorem exactCheck (w : World) (a : Selection br ks index n m k) :
    answer (check pow18 pr ctx b p) w = some a ↔
      w ∈ live pow18 pr ctx b p ∧ answer p w = a := by
  let u := answer p w
  let c := core pow18 pr ctx b u
  have eq : answer (check pow18 pr ctx b p) w =
      if cost c w ≤ b then (value c w).map (fun _ => u) else none := by
    unfold check
    change value (OracleProgram.bind p _) w = _
    rw [result]
    unfold value
    rw [monitored]
    rfl
  rw [eq]
  constructor
  · split
    · rename_i short
      intro h
      obtain ⟨⟨z,r,o⟩,hit,ea⟩ := Option.map_eq_some_iff.mp h
      exact ⟨⟨z,r,o,(WhirPrefixCongruence.done b _).mpr ⟨short,hit⟩⟩,ea⟩
    · simp
  · rintro ⟨⟨z,r,o,done⟩,rfl⟩
    have exec : cost c w ≤ b ∧ value c w = some (z,r,o) :=
      (WhirPrefixCongruence.done b _).mp done
    rw [ite_eq_left exec.1,exec.2]
    rfl

theorem reached (w : World) (h : failure pow18 pr ctx b p w) :
    w ∈ live pow18 pr ctx b p ∧ cost (core pow18 pr ctx b (answer p w)) w ≤ b := by
  obtain ⟨a,hit,_⟩ := h
  refine ⟨⟨a,hit⟩,?_⟩
  obtain ⟨r,o,done⟩ := hit
  exact ((WhirPrefixCongruence.done b _).mp done).1

theorem comparison :
    peak p (live pow18 pr ctx b p) (view (check pow18 pr ctx b p)) ≤
      peak p (live pow18 pr ctx b p) (view p) ∧
    peak p (live pow18 pr ctx b p) (view p) ≤ WhirHonestViewRank.peak p :=
  ⟨WhirHonestLiveMenu.minimal _ _ _ _ (exactCheck pow18 pr ctx b p) (guarded p),
    WhirHonestLiveMenu.noLarger _ _⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestLiveCheck
