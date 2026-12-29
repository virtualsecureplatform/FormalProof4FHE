module
public import FormalProof4FHE.HasteBoots.HayateArchiveRead

@[expose] public section
/-!
# Advance to the next oracle call

A verifier can spend arbitrarily many of its finitely many
scheduled steps on local computation. Starting at any time index,
run all consecutive local steps without reading the world. Both
the original clock and state are returned to the next query.
-/
namespace FormalProof4FHE.HasteBoots.HayateSkipLocal

open InputIndexedOracle (World)
open HayateXofReader (Verifier run)
open HayateArchive (book save)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 17500

variable {m : ℕ} {S : Type} (v : Verifier m S)

def skip : ℕ → ℕ → S → ℕ × S
  | 0, i, t => (i,t)
  | n+1, i, t =>
    if v.ask i t = none then skip n (i+1) (v.advance i t none) else (i,t)

variable (w : World) (s : S) (limit : ℕ)

structure Stopped (z : ℕ × S) : Prop where
  before : z.1 ≤ limit
  state : z.2 = run v w s z.1
  next : z.1 < limit → ∃ x, v.ask z.1 z.2 = some x

theorem seek (fuel i : ℕ) (eq : i+fuel = limit) :
    let z := skip v fuel i (run v w s i)
    Stopped v w s limit z ∧ book v w s z.1 = book v w s i := by
  induction fuel generalizing i with
  | zero =>
    exact ⟨⟨eq.le,rfl,fun h => False.elim ((Nat.not_lt_of_ge eq.ge) h)⟩,rfl⟩
  | succ fuel ih =>
    cases e : v.ask i (run v w s i) with
    | some x =>
      rw [skip,ite_eq_right (by rw [e]; simp)]
      exact ⟨⟨by dsimp; omega,rfl,fun _ => ⟨x,e⟩⟩,rfl⟩
    | none =>
      have move : run v w s (i+1) = v.advance i (run v w s i) none := by
        rw [run,e]
        rfl
      have same : book v w s (i+1) = book v w s i := by
        rw [HayateArchive.next,e]
        simp only [save,List.append_nil]
      rw [skip,ite_eq_left e,← move]
      obtain ⟨done,h⟩ := ih (i+1) (by omega)
      exact ⟨done,h.trans same⟩

theorem length_le {i j : ℕ} (h : i ≤ j) :
    (book v w s i).length ≤ (book v w s j).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [HayateArchive.next,List.length_append]
    exact ih.trans (Nat.le_add_right _ _)

theorem more {i : ℕ} (early : i < limit)
    (query : ∃ x, v.ask i (run v w s i) = some x) :
    (book v w s i).length < (book v w s limit).length := by
  apply Nat.lt_of_lt_of_le _ (length_le v w s early)
  obtain ⟨x,h⟩ := query
  change _ < (book v w s (i+1)).length
  simp [HayateArchive.next,h,save]

end
end FormalProof4FHE.HasteBoots.HayateSkipLocal
