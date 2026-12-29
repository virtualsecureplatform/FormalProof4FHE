module
public import FormalProof4FHE.HasteBoots.HayateScript

@[expose] public section
/-!
# A loop of scalar requests

The verifier builds the vector from left to right, using zeros for
unknown coordinates. If the event at each step depends only on its
prefix then the log records the same event when evaluated against
the complete vector.
-/
namespace FormalProof4FHE.HasteBoots.HayateLoop

open HayateProfiles (Tape)
open HayateChecks HayateCosts HayateScript
open HayateGoldSix (K)
open scoped Classical
noncomputable section

set_option maxHeartbeats 900000
set_option maxRecDepth 16000

abbrev Tight := {t : Test // light t.bad}

def scalar (bad : K → Prop) (bound : (Finset.univ.filter bad).card ≤ 2^88) : Tight :=
  ⟨.field _ (bound.trans (by decide)),HayateCosts.field _ bound⟩

abbrev Tests (r : ℕ) := Fin r → (Fin r → Tape) → Tight

variable {r : ℕ}

def tail (t : Tests (r+1)) (x : Tape) : Tests r :=
  fun i xs => t i.succ (Fin.cons x xs)

def causal (t : Tests r) :=
  ∀ (i : Fin r) (x y : Fin r → Tape), (∀ j, j.val < i.val → x j = y j) →
    (t i x).1.bad = (t i y).1.bad

theorem causal_tail {t : Tests (r+1)} (h : causal t) (x : Tape) : causal (tail t x) := by
  intro i a b agree
  apply h
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa using agree j

def loop : (r : ℕ) → Tests r → Script (Fin r → Tape) (List.replicate r false)
  | 0, _ => .done Fin.elim0
  | r+1, t => .ask (t 0 0).1 (fun _ => (t 0 0).2)
      (fun x => (loop r (tail t x)).map (fun xs => Fin.cons x xs))

theorem recorded {log : Log} (t : Tests r) {raw : Fin r → Tape} (h : causal t)
    (pass : Runs log (loop r t) raw) : ∀ j, log (raw j) (t j raw).1.bad := by
  induction r with
  | zero => exact fun i => Fin.elim0 i
  | succ r ih =>
    rw [loop] at pass
    cases pass with
    | ask _ _ _ x seen cont =>
      obtain ⟨xs,hxs,rfl⟩ := Runs.map cont
      intro j
      cases j using Fin.cases with
      | zero =>
        rw [h 0 _ 0 (by simp),Fin.cons_zero]
        exact seen
      | succ j =>
        rw [Fin.cons_succ]
        exact ih (tail t x) (causal_tail h x) hxs j

end
end FormalProof4FHE.HasteBoots.HayateLoop
