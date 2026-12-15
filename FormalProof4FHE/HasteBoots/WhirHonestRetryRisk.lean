module
public import FormalProof4FHE.HasteBoots.WhirHonestRetryInspect

@[expose] public section
/-! Adaptive ROM charge for a small set of reciprocal values chosen
using the earlier tuple scalar. No independence of retry outcomes or
fixed input transcript is required. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetryRisk
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirParameters (goldExt4Size)
open WhirSharedMachine (shared history)
open WhirGamma (completed completed_observed trials)
open WhirLookupRetry (label)
open WhirHonestRetryPosition (distance Pair)
open WhirHonestRetryInspect (inspect certified safe recovered)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (pr : Digest) (q : ℕ) (test : K → K → Prop) (E : ℕ)
    (small : ∀ y, (univ.filter (test y)).card ≤ E)

def hit (i : ℕ) : Set World := {w | ∃ (a b xs post : Input) (y z : K),
  completed pr (label true) a b y (shared w) (history step q start w).2 ∧
  a <+: xs ∧ xs.length = a.length + distance pr i ∧
  completed pr (label false) xs post z (shared w) (history step q start w).2 ∧ test y z}

include small in
theorem trial (i : ℕ) :
    law (hit step start pr q test i) ≤ (q : ENNReal) * ((E : ENNReal) / goldExt4Size) := by
  obtain ⟨exc,bound,ok⟩ := trials step start pr q (label false) (inspect pr i)
    (certified pr i) (safe pr i) (fun _ => test) E (fun _ => small)
  refine (measure_mono ?_).trans bound
  rintro w ⟨a,b,xs,post,y,z,first,sub,sz,last,bad⟩
  by_contra outside
  exact ok w outside xs z (completed_observed step start pr q last) y
    (recovered pr i first sub sz) bad

def loss (attempts : ℕ) : Set World := {w | ∃ y z,
  Pair pr attempts w (history step q start w).2 y z ∧ test y z}

def risk (q attempts E : ℕ) :=
  (attempts : ENNReal) * ((q : ENNReal) * ((E : ENNReal) / goldExt4Size))

include small in
theorem bound (attempts : ℕ) :
    law (loss step start pr q test attempts) ≤ risk q attempts E := by
  let events := fun i : Fin attempts => hit step start pr q test i.val
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law events).trans ?_)
  · rintro w ⟨y,z,⟨i,a,b,xs,post,first,sub,sz,last⟩,bad⟩
    exact Set.mem_iUnion.mpr ⟨i,a,b,xs,post,y,z,first,sub,sz,last,bad⟩
  · simpa [risk,Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin attempts => fun _ => trial step start pr q test E small i.val)

end
end FormalProof4FHE.HasteBoots.WhirHonestRetryRisk
