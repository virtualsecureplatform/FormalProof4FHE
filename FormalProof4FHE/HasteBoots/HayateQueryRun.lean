module
public import FormalProof4FHE.HasteBoots.HayateSkipLocal

@[expose] public section
/-!
# One oracle call per step of the simulated verifier

The simulation stops just before the next oracle call. The
ordered record includes repetitions. Once the original verifier
has completed, additional simulation steps leave everything alone.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryRun

open InputIndexedOracle (World shake)
open HayateXofReader (Verifier run old)
open HayateWire (contents)
open HayateArchive (book save page cache)
open HayateSkipLocal (skip seek Stopped)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {m : ℕ} {S : Type} (v : Verifier m S) (limit : ℕ)

def machine : Verifier m (ℕ × S) where
  ask _ z := if z.1 < limit then v.ask z.1 z.2 else none
  advance _ z a :=
    if z.1 < limit then skip v (limit-(z.1+1)) (z.1+1) (v.advance z.1 z.2 a) else z

def start (s : S) := skip v limit 0 s

variable (w : World) (s : S) (n : ℕ)

def position := run (machine v limit) w (start v limit s) n
def log := book (machine v limit) w (start v limit s) n

local notation "here" => (position v limit w s n)

theorem step {x : HayateWire.Bounded m} (lt : here.1 < limit)
    (eq : v.ask here.1 here.2 = some x) :
    position v limit w s (n+1) = skip v (limit-(here.1+1)) (here.1+1)
      (v.advance here.1 here.2 (some (shake w (contents x)))) ∧
    log v limit w s (n+1) = log v limit w s n ++ [(x,page (shake w (contents x)))] := by
  unfold position at *
  unfold log
  rw [run,HayateArchive.next]
  unfold machine at lt eq ⊢
  simp only [ite_eq_left lt,eq,Option.map_some,save,and_self]

theorem done (endAt : here.1 = limit) :
    position v limit w s (n+1) = here ∧ log v limit w s (n+1) = log v limit w s n := by
  have no := Nat.not_lt_of_ge endAt.ge
  unfold position at *
  unfold log
  rw [run,HayateArchive.next]
  unfold machine at no ⊢
  simp only [ite_eq_right no,Option.map_none,save,List.append_nil,and_self]

structure Aligned : Prop where
  stop : Stopped v w s limit here
  same : log v limit w s n = book v w s here.1
  upper : (log v limit w s n).length ≤ n
  exactCount : here.1 < limit → (log v limit w s n).length = n

theorem aligned : Aligned v limit w s n := by
  induction n with
  | zero =>
    have h := seek v w s limit limit 0 (Nat.zero_add _)
    exact ⟨h.1,h.2.symm,le_rfl,fun _ => rfl⟩
  | succ n ih =>
    let a := position v limit w s n
    have before : a.1 ≤ limit := ih.stop.before
    rcases before.eq_or_lt with endAt|lt
    · obtain ⟨state,bookEq⟩ := done v limit w s n endAt
      refine ⟨state.symm ▸ ih.stop,?_,?_,?_⟩
      · rw [state,bookEq,ih.same]
      · rw [bookEq]
        exact Nat.le_succ_of_le ih.upper
      rw [state]
      exact fun late => False.elim (Nat.not_lt_of_ge endAt.ge late)
    obtain ⟨x,eq⟩ := ih.stop.next lt
    obtain ⟨state,bookEq⟩ := step v limit w s n lt eq
    have ask : v.ask a.1 (run v w s a.1) = some x := by
      rw [← ih.stop.state]
      exact eq
    have stepEq : run v w s (a.1+1) =
        v.advance a.1 a.2 (some (shake w (contents x))) := by
      rw [run,ask,← ih.stop.state]
      rfl
    have progress := seek v w s limit (limit-(a.1+1)) (a.1+1) (by omega)
    dsimp only at progress
    rw [stepEq] at progress
    have len : (log v limit w s (n+1)).length = n+1 := by
      rw [bookEq,List.length_append,ih.exactCount lt]
      rfl
    refine ⟨?_,?_,len.le,fun _ => len⟩
    · rw [state]
      exact progress.1
    rw [state,bookEq,ih.same,progress.2,HayateArchive.next,ask]
    rfl

theorem complete : here.1 = limit ↔ (book v w s limit).length ≤ n := by
  have h := aligned v limit w s n
  constructor
  · intro eq
    rw [← eq,← h.same]
    exact h.upper
  intro bound
  apply h.stop.before.eq_or_lt.resolve_right
  intro lt
  have next := h.stop.next lt
  rw [h.stop.state] at next
  have large := HayateSkipLocal.more v w s limit lt next
  rw [← h.same,h.exactCount lt] at large
  exact Nat.not_lt_of_ge bound large

theorem finished (bound : (book v w s limit).length ≤ n) :
    here = (limit,run v w s limit) ∧ log v limit w s n = book v w s limit := by
  have endAt := (complete v limit w s n).mpr bound
  have h := aligned v limit w s n
  exact ⟨Prod.ext endAt (h.stop.state.trans (congrArg (run v w s) endAt)),
    h.same.trans (congrArg (book v w s) endAt)⟩

end
end FormalProof4FHE.HasteBoots.HayateQueryRun
