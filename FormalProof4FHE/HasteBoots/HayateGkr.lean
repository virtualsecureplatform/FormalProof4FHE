module
public import FormalProof4FHE.HasteBoots.HayateGrand

@[expose] public section
/-!
# Multiplicative GKR on authenticated terminal evaluations

The replay takes only prover messages and the public lookup geometry.
Each challenge comes from the next tape. On a first reciprocal
rejection we conservatively accept the entire path. For every other
accepting run, the same source tuple that satisfies the terminal
openings satisfies all the lookup requests.
-/
namespace FormalProof4FHE.HasteBoots.HayateGkr

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateCubic (Pool Point)
open HayateScript HayateChecks HayateGrand
open HayateProductTree (Result)
open WhirSharedSumcheck (folds)
open WhirAuxLinear (combine)
open Protocol16VirtualAndQromSecurity (epsHayateMultGkr lookupExtra)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {I : Type} {j n k : ℕ} {log : Log}

theorem linear (xs : List K) (z : K) (a : Fin k → K) (v : Fin k → Row) (l : ℕ) :
    folds xs (fun m => z + ∑ h, a h * v h m) l =
      z + ∑ h, a h * folds xs (v h) l := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have step : WhirSharedSumcheck.fold (fun m => z + ∑ h, a h * v h m) x =
        fun m => z + ∑ h, a h * WhirSharedSumcheck.fold (v h) x m := by
      funext m
      simp only [WhirSharedSumcheck.fold,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
        Finset.mul_sum,mul_add,Finset.sum_add_distrib,add_assoc]
      congr 2
      apply Finset.sum_congr rfl
      intro h _
      ring
    rw [folds,step,ih]
    rfl

def calls (j n : ℕ) := List.replicate (2*(j+1)) false ++ HayateProductTree.calls n

theorem count (j n : ℕ) :
    2*(calls j n).length = 4*(j+1)+2+n*(n+5) ∧ (calls j n).count true = 0 := by
  obtain ⟨a,b⟩ := HayateProductTree.count n
  simp [calls,List.count_replicate,b]
  omega

theorem small (hj : j+1 ≤ 18) (hn : n+1 ≤ 31) : (calls j n).length ≤ 562 := by
  have h := (count j n).1
  have m := Nat.mul_le_mul (show n ≤ 30 by omega) (show n+5 ≤ 35 by omega)
  omega

structure Data (I : Type) (j n : ℕ) where
  tasks : Fin (j+1) → Job I (n+1)
  path : HayateProductTree.Path (j+1) n
  width : j+1 ≤ 18
  height : n+1 ≤ 31

structure Output (j n : ℕ) where
  coins : Coins (j+1)
  tree : Result (j+1) n

namespace Data

variable (p : Pool I) (s : Data I j n)

def play : Script (Output j n) (calls j n) :=
  (HayateGrand.draw p s.height (j+1) s.tasks).bind fun c =>
  (HayateProductTree.play p (j := j) (by have := s.width; omega)
    (target s.tasks c) s.path (leaves s.tasks c)).map fun tree => ⟨c,tree⟩

abbrev Values := ∀ l, Fin ((s.tasks l).degree+1) → K

def authentic (a : s.Values) (out : Output j n) (i : I) :=
  ∀ l h, a l h = folds (List.ofFn out.tree.point) ((s.tasks l).source i h) 0

def terminal (a : s.Values) (out : Output j n) :=
  ∀ l, out.tree.values l = (out.coins l).2 + combine (a l) (out.coins l).1

def valid (i : I) := ∀ l, (s.tasks l).valid i

theorem recover {out : Output j n} (safe : Safe log) (run : Runs log (play p s) out) :
    ¬ retry s.tasks out.coins ∧ ∀ i ∈ p.list, ∀ a : s.Values,
      out.tree.ok → s.terminal a out → s.authentic a out i → s.valid i := by
  obtain ⟨c,hc,rest⟩ := run.bind
  obtain ⟨tree,ht,rfl⟩ := rest.map
  obtain ⟨clean,good⟩ := HayateGrand.recover p s.height _ safe hc
  refine ⟨clean,?_⟩
  intro i hi a ok eq honest
  apply good i hi
  apply HayateProductTree.recover p _ _ _ _ safe ht ok hi
  funext l
  refine Eq.trans ?_ (eq l).symm
  unfold authentic at honest
  simp only [HayateProductLayer.read,leaves,combine,honest]
  exact linear (List.ofFn tree.point) (c l).2 (fun h => (c l).1^h.val)
    ((s.tasks l).source i) 0

end Data

/-- The elementary one-candidate union bound in field elements, for
    comparison with the pre-compiler rational error budget. -/
def numerator (j n : ℕ) :=
  HayateProductTree.risk j n + (j+1)*(2^(n+1)+lookupExtra)

theorem budget (j n fieldSize : ℕ) :
    (numerator j n : ℚ) / fieldSize ≤ epsHayateMultGkr (n+1) (j+1) fieldSize := by
  have r := HayateProductTree.risk_le j n
  have upper : 2*numerator j n ≤ (n+1)*(3*(n+1)+1) +
      2*((n+1)*(j+1)+(j+1)*2^(n+1)+lookupExtra*(j+1)) := by
    unfold numerator
    nlinarith
  unfold epsHayateMultGkr LiftWhirAndGkr.epsLogUpGkrSingle
  rw [← div_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have up := Nat.cast_le (α := ℚ) |>.mpr upper
  push_cast at *
  linarith

end
end FormalProof4FHE.HasteBoots.HayateGkr
