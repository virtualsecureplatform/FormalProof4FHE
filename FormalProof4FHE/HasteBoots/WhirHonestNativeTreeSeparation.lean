module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDigest

@[expose] public section
/-! If two equal-depth Merkle roots coincide on a collision-free log,
the leftmost leaf encodings coincide. Only hashes actually made by the
two programs enter the argument. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeTreeSeparation
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirHonestRootProgram (up reduce hash program computed)
open WhirHonestTree (digest root)
open WhirSharedMachine (shared exposed)
open WhirHonestAdaptivePlan (value cost)
open WhirMultiProof (node node_inj)
noncomputable section

abbrev Tree := Program Digest
variable (w : World)
def log (p : Tree) := (run p (shared w)).run.2
def Safe (obs : List Observation) :=
  Set.InjOn (digest w) {x | obs.any (exposed x) = true}

variable (obs : List Observation)
private theorem seen (x : Input) (h : (log w (hash x)).Sublist obs) :
    obs.any (exposed x) = true := by
  apply List.any_eq_true.mpr
  exact ⟨.hash x (List.ofFn (digest w x)),h.subset (List.mem_cons_self ..),by simp [exposed]⟩

def label (l : ℕ) (f : ℕ → Tree) := node l 0 (value (f 0) w,value (f 1) w)

theorem step (l : ℕ) (f : ℕ → Tree) :
    value (up l f 0) w = digest w (label w l f) ∧
    log w (up l f 0) = log w (f 0) ++ (log w (f 1) ++ log w (hash (label w l f))) := by
  unfold value log up label
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  exact ⟨rfl,rfl⟩

theorem first (h l : ℕ) (f g : ℕ → Tree) (ok : Safe w obs)
    (a : (log w (reduce h l f)).Sublist obs) (b : (log w (reduce h l g)).Sublist obs)
    (eq : value (reduce h l f) w = value (reduce h l g) w) :
    (log w (f 0)).Sublist obs ∧ (log w (g 0)).Sublist obs ∧
      value (f 0) w = value (g 0) w := by
  induction h generalizing l f g with
  | zero => exact ⟨a,b,eq⟩
  | succ h ih =>
    rw [reduce] at a b
    rw [reduce,reduce] at eq
    obtain ⟨left,right,same⟩ := ih _ _ _ a b eq
    have x := step w (l+1) f
    have y := step w (l+1) g
    rw [x.2] at left
    rw [y.2] at right
    rw [x.1,y.1] at same
    have hit (p q : List Observation) (s : Input)
        (sub : (p ++ (q ++ log w (hash s))).Sublist obs) :
        obs.any (exposed s) = true :=
      seen w obs s ((List.sublist_append_right _ _).trans
        ((List.sublist_append_right _ _).trans sub))
    have keys := ok (hit _ _ _ left) (hit _ _ _ right) same
    exact ⟨(List.sublist_append_left _ _).trans left,
      (List.sublist_append_left _ _).trans right,congrArg (fun p : Digest × Digest => p.1) (node_inj _ _ keys)⟩

def draw (f : ℕ → Input) := program (fun _ x => x) f 19

theorem different (f g : ℕ → Input) (ok : Safe w obs)
    (a : (log w (draw f)).Sublist obs) (b : (log w (draw g)).Sublist obs)
    (ne : f 0 ≠ g 0) : value (draw f) w ≠ value (draw g) w := by
  intro eq
  obtain ⟨x,y,same⟩ := first w obs 19 0 (fun i => hash (f i)) (fun i => hash (g i)) ok a b eq
  exact ne (ok (seen w obs _ x) (seen w obs _ y) same)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeTreeSeparation
