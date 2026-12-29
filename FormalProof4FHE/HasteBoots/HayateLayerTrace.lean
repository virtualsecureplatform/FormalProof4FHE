module
public import FormalProof4FHE.HasteBoots.HayateTreePage

@[expose] public section
/-!
# From a depth-first Merkle program to independent work at each level

The permutation includes the output of every query. In particular,
equal inputs at distinct positions retain their full multiplicity.
The digest at each child is indexed by its position in the tree.
-/
namespace FormalProof4FHE.HasteBoots.HayateLayerTrace

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open OracleProgram (Program)
open WhirHonestSiblings (Layer children)
open WhirHonestRootProgram (up reduce hash)
open WhirHonestTree (rise layer)
open WhirMultiProof (node)
open HayateHashProgram (value trace bind_trace bind_value hash_value)
open HayateTreeRun (labels)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

structure Order where
  indices : ℕ → ℕ → List ℕ
  complete : ∀ l n, (indices l n).Perm (List.range n)

def forward : Order := ⟨fun _ => List.range, fun _ _ => .refl _⟩

variable (w : World) (l : ℕ) (f : ℕ → Program Digest)

def call (x : Input) : Observation :=
  .hash x (List.ofFn (HayateOracleSetup.hash w x))

def combine (g : Layer) (i : ℕ) := call w (node l i (children g i).2)

theorem single (x : Input) : trace w (hash x) = [call w x] := rfl

theorem values : labels w (up l f) = rise w l (labels w f) := by
  funext i
  unfold labels up
  rw [bind_value,bind_value,hash_value]
  rfl

theorem visit (i : ℕ) : trace w (up l f i) =
    trace w (f (2*i)) ++ (trace w (f (2*i+1)) ++ [combine w l (labels w f) i]) := by
  rw [up,bind_trace,bind_trace,single]
  rfl

theorem pairs (n start : ℕ) :
    ((List.range' start n).flatMap fun i => trace w (up l f i)).Perm
      (((List.range' (2*start) (2*n)).flatMap fun i => trace w (f i)) ++
        (List.range' start n).map (combine w l (labels w f))) := by
  induction n generalizing start with
  | zero => exact .refl []
  | succ n ih =>
    rw [Nat.mul_succ,List.range'_succ,List.range'_succ,List.range'_succ]
    simp only [List.flatMap_cons,List.map_cons,visit w l f start,List.append_assoc]
    rw [show 2*start+1+1 = 2*(start+1) by omega]
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact (List.Perm.append_left [combine w l (labels w f) start] (ih (start+1))).trans
      (List.perm_append_comm_assoc [_] _ _)

variable (o : Order)

def parents : ℕ → ℕ → Layer → List Observation
  | 0, _, _ => []
  | b+1, j, g =>
    (o.indices (j+1) (2^b)).map (combine w (j+1) g) ++
      parents b (j+1) (rise w (j+1) g)

theorem levels (b : ℕ) :
    (trace w (reduce b l f)).Perm
      (((List.range (2^b)).flatMap fun i => trace w (f i)) ++
        parents w o b l (labels w f)) := by
  induction b generalizing l f with
  | zero =>
    simp [reduce,parents,List.range_one]
  | succ b ih =>
    rw [reduce,parents,pow_succ']
    have lower := ih (l+1) (up (l+1) f)
    rw [values] at lower
    apply lower.trans
    rw [← List.append_assoc]
    apply List.Perm.append_right
    have order := (o.complete (l+1) (2^b)).symm.map (combine w (l+1) (labels w f))
    rw [List.range_eq_range',List.range_eq_range']
    rw [List.range_eq_range'] at order
    exact (pairs w (l+1) f _ 0).trans (List.Perm.append_left _ order)

variable {P : Type} (enc : ℕ → P → Input) (data : ℕ → P) (b : ℕ)

def tree :=
  (o.indices 0 (2^b)).map (fun i => call w (enc i (data i))) ++
    parents w o b 0 (layer w enc data)

theorem perm :
    (trace w (WhirHonestRootProgram.program enc data b)).Perm (tree w o enc data b) := by
  apply (levels w 0 (fun i => hash (enc i (data i))) o b).trans
  unfold tree
  apply List.Perm.append_right
  refine List.Perm.trans ?_ ((o.complete 0 (2^b)).symm.map _)
  simp only [single]
  induction List.range (2^b) with
  | nil => exact .refl []
  | cons a as ih => exact ih.cons _

end
end FormalProof4FHE.HasteBoots.HayateLayerTrace
