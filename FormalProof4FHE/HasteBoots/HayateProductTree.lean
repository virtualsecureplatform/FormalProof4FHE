module
public import FormalProof4FHE.HasteBoots.HayateProductLayer

@[expose] public section
/-!
# All layers of the multiplicative GKR product tree

Replay starts with the two top evaluations per request. Each subsequent
layer uses successively longer suffixes. The only residual check is the
opening of the leaf tables at a single common point.
-/
namespace FormalProof4FHE.HasteBoots.HayateProductTree

open HayateGoldSix (K)
open HayateCubic (Point Pool)
open HayateScript HayateChecks HayateProductLayer
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {j n : ℕ} {I : Type} {log : Log}

def grand (n : ℕ) (v : Level j) : Claims j := fun i => ∏ l ∈ range (2^n), v i l

theorem pair (f : ℕ → K) (d : ℕ) :
    ∏ l ∈ range (2*d), f l = ∏ l ∈ range d, (f (2*l)*f (2*l+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ,mul_assoc]

theorem descend (v : Level j) (d : ℕ) : grand (d+1) v = grand d (parent v) := by
  funext i
  rw [grand,pow_succ',pair]
  rfl

theorem top (v : Level j) : grand 1 v = products (children v (k := 0) Fin.elim0) := by
  funext i
  simp [grand,products,children,WhirSharedSumcheck.folds,prod_range_succ]

inductive Path (j : ℕ) : ℕ → Type where
  | top (child : Pairs j) : Path j 0
  | step {n : ℕ} (prev : Path j n) (layer : Proof j (n+1)) : Path j (n+1)

structure Result (j n : ℕ) where
  ok : Prop
  point : Point (n+1)
  values : Claims j

def calls : ℕ → List Bool
  | 0 => [false]
  | n+1 => calls n ++ budget (n+1)

theorem count (n : ℕ) :
    2*(calls n).length = 2 + n*(n+5) ∧ (calls n).count true = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [calls,budget,List.length_append,List.length_replicate,List.count_append,
      List.count_replicate,ih.2]
    simp
    nlinarith [ih.1]

variable (p : Pool I) (jobs : j ≤ 2^53) (target : Claims (j+1))

def play : {n : ℕ} → Path (j+1) n → (I → Level (j+1)) →
    Script (Result (j+1) n) (calls n)
  | _, .top u, v =>
    (p.ask (fun i => loss (children (v i) (k := 0) Fin.elim0) u)
      (fun _ _ => (loss_count _ _).trans (by decide))).map fun z =>
    ⟨products u = target,Fin.cons z Fin.elim0,mix u z⟩
  | _, .step path layer, v =>
    (play path (fun i => parent (v i))).bind fun prev =>
    (Proof.play p layer prev.point prev.values v jobs).map fun c =>
    ⟨prev.ok ∧ layer.verify prev.point prev.values c,c.point,mix layer.child c.mu⟩

theorem recover (path : Path (j+1) n) (v : I → Level (j+1)) {out : Result (j+1) n}
    (safe : Safe log) (run : Runs log (play p jobs target path v) out) (ok : out.ok)
    {i : I} (hi : i ∈ p.list) (terminal : read (v i) out.point = out.values) :
    grand (n+1) (v i) = target := by
  induction path generalizing v with
  | top u =>
    rw [play] at run
    obtain ⟨z,hz,rfl⟩ := run.map
    have eq : children (v i) (k := 0) Fin.elim0 = u := by
      by_contra ne
      exact p.clean _ _ safe hz hi
        ⟨ne,(read_children (v i) (k := 0) Fin.elim0 z).symm.trans terminal⟩
    rw [top,eq]
    exact ok
  | step path layer ih =>
    rw [play] at run
    obtain ⟨prev,hp,hs⟩ := run.bind
    obtain ⟨c,hc,rfl⟩ := hs.map
    rw [descend]
    exact ih (fun i => parent (v i)) hp ok.1
      (layer.recover p prev.point prev.values v safe hc ok.2 hi terminal)

/-- Twice the numerator for the top and layer transitions. Each
    layer at width k uses one degree-j batch, k cubics and one line. -/
def risk (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => risk j n + j + 3*(n+1) + 1

theorem risk_exact (j n : ℕ) :
    2*risk j n = 2*(n+1) + 2*j*n + 3*n*(n+1) := by
  induction n with
  | zero => simp [risk]
  | succ n ih => rw [risk]; nlinarith

theorem risk_le (j n : ℕ) :
    2*risk j n ≤ (n+1)*(3*(n+1)+1) + 2*(n+1)*(j+1) := by
  rw [risk_exact]
  nlinarith

end
end FormalProof4FHE.HasteBoots.HayateProductTree
