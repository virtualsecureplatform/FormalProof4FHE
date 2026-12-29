module
public import FormalProof4FHE.HasteBoots.HayateRouting

@[expose] public section
/-!
# Recovering the registered affine forms from the parsed jobs

The parser compares functions on all candidate tuples. To identify
a column, use a constant row polynomial at each physical address.
Testing the zero vector and each unit vector determines the
constant and all coefficients. The argument preserves tuple order.
-/
namespace FormalProof4FHE.HasteBoots.HayateRecognize

open HayateRouting (Form evaluate project registered routed)
open HayateGoldSix (K)
open HayateCandidates (polynomial recovered)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateRegistry (Registry)
open HayateLocations (Located)
open HayateComparison (cell)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {r d g j n : ℕ}

theorem identified {f h : Form r} (eq : ∀ x, evaluate x f = evaluate x h) : f = h := by
  have z : f none = h none := by simpa [evaluate] using eq 0
  funext i
  cases i with
  | none => exact z
  | some i =>
    simpa [evaluate,Pi.single_apply,z,ite_mul] using eq (Pi.single i 1)

theorem list {a b : List (Form r)}
    (eq : ∀ x, a.map (evaluate x) = b.map (evaluate x)) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b
    · rfl
    have := eq 0
    contradiction
  | cons f a ih =>
    cases b with
    | nil =>
      have := eq 0
      contradiction
    | cons h b =>
      simp only [List.map_cons,List.cons.injEq] at eq
      exact congrArg₂ List.cons (identified fun x => (eq x).1) (ih fun x => (eq x).2)

def test (d : ℕ) (x : Fin r → K) : Tuple r :=
  fun i => polynomial d (fun _ => x i)

theorem value (x : Fin r → K) (l : ℕ) (lt : l < 2^d) :
    (fun i => Trace.rows (d := d) (test d x) i l) = x := by
  funext i
  exact recovered d (fun _ => x i) l lt

variable (s : Registry r d g j n) {gate block l : ℕ} {z : Fin (2^(n+1))}

theorem registers (pos : Located s.layout d z.val gate block l)
    (i : Fin (j+1)) (fs : List (Form r)) (allow : List K → Prop)
    (ok : ∀ u, cell (s.data.tasks i) u z
      (fs.map (evaluate (fun a => Trace.rows (d := d) u a l))) allow) :
    registered s i gate block fs allow := by
  refine ⟨list ?_,(ok (test d 0)).2⟩
  intro x
  have hit := (ok (test d x)).1
  rw [value x l pos.fits] at hit
  rw [List.map_ofFn,← hit]
  apply congrArg List.ofFn
  funext h
  have one := routed s pos ((s.tasks i).source h) (test d x)
  rw [value x l pos.fits] at one
  exact one.symm

end
end FormalProof4FHE.HasteBoots.HayateRecognize
