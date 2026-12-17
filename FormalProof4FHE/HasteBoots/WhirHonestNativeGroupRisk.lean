module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeTreeSeparation
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroups

@[expose] public section
/-! Bundle all three main commitment trees in a single cache bound.
Identical intermediate digests require no independence assumption. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativeTreeSeparation (Tree log Safe draw different)
open WhirHonestAdaptivePlan (value cost charge)
open WhirHonestRootProgram (computed)
open WhirSharedMachine (shared seen history)
open WhirMerkleCache (cache cache_eq)
open WhirHonestTree (digest)
noncomputable section

variable (f : Fin 3 → ℕ → Input) (w : World)
def triple (p : Fin 3 → Tree) := OracleProgram.bind (p 0) fun _ =>
  OracleProgram.bind (p 1) fun _ => p 2
def program := triple (fun i => draw (f i))

theorem price : cost (program f) w ≤ 2^22 := by
  have h (i : Fin 3) : cost (draw (f i)) w = 2^(19+1)-1 :=
    (computed w (fun _ x => x) (f i) 19).2
  rw [program,triple,charge,charge,h,h,h]
  decide

private theorem sub (p : Fin 3 → Tree) (i : Fin 3) : (log w (p i)).Sublist (log w (triple p)) := by
  have eq : log w (triple p) =
      log w (p 0) ++ (log w (p 1) ++ log w (p 2)) := by
    simp only [log,triple,OracleProgram.run_bind,ObservationReplay.run_bind]
  rw [eq]
  fin_cases i
  · exact List.sublist_append_left _ _
  · exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  · exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)

theorem included (i : Fin 3) : (log w (draw (f i))).Sublist (log w (program f)) :=
  sub w (fun j => draw (f j)) i

private theorem risk (p : Tree) (limit : ∀ z, cost p z ≤ 2^22) : law {z | ¬ Safe z (log z p)} ≤ WhirSeedOrder.risk (2^22) := by
  refine (measure_mono ?_).trans (WhirFirstCache.collision OracleProgramMachine.step
    p (2^22))
  intro z bad
  have found (x : Input) (hx : (log z p).any (WhirSharedMachine.exposed x) = true) :
      cache OracleProgramMachine.step p (2^22) z x = some (digest z x) := by
    refine (cache_eq ..).mpr ⟨?_,rfl⟩
    rw [seen,history,OracleProgramMachine.take_run,
      (WhirPrefixCongruence.prefix_data p (shared z) _).1,
      List.take_of_length_le (limit z)]
    exact hx
  by_contra no
  apply bad
  intro x hx y hy eq
  by_contra ne
  exact no ⟨x,y,digest z y,ne,(found x hx).trans (congrArg some eq),found y hy⟩

theorem safe : law {z | ¬ Safe z (log z (program f))} ≤ WhirSeedOrder.risk (2^22) :=
  risk (program f) (price f)

theorem distinct (h : Function.Injective (fun i => f i 0))
    (ok : Safe w (log w (program f))) :
    Function.Injective (fun i => value (draw (f i)) w) := by
  intro i j eq
  by_contra ne
  exact different w _ _ _ ok (included f w i) (included f w j) (h.ne ne) eq

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupRisk
