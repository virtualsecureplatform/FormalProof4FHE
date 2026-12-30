module
public import FormalProof4FHE.HasteBoots.HayateSwitchUpdateCalls

@[expose] public section
/-! Zip the points with their coefficient slice, in order. Each
iteration constructs one new tensor and appends it after the old terms. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}

namespace Update
variable (s : Input p) (r : R p)

theorem zip_start : Path (frame s r 10) 6 (points s r 0) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.iter (min p.t (p.t+s.S.card)) s.sampled 0 = _
  rw [min_eq_left (Nat.le_add_right _ _)]

def tensor (i : Fin p.t) := equalityTerm (s.z i) (s.scalar i)

def extended (n : ℕ) : R p := {r with terms := r.terms ++ portion (tensor s) n}

variable (i : Fin p.t)

def sample := frame s r 29
  [(35,.iter p.t s.sampled (i.val+1)),
    (36,.present (.pair (.custom (.point (s.z i))) (ext (s.scalar i))))]

def built := frame s r 42
  [(35,.iter p.t s.sampled (i.val+1)),(43,.subptr owner [2]),(45,ext (s.scalar i)),
    (47,.custom (.factors fun j => low (s.z i j)))]

theorem read_point : Path (points s r i) 1 (sample s r i) := by
  intro b
  let m := (points s r i).before (vm p) Code.add b 0
  change Code.Entry.has _ (Code.resume 36 29 (if i.val < p.t then
    some (.present (s.sampled i),m.write 35 (.iter p.t s.sampled (i.val+1)))
    else some (.absent,m)))
  rw [ite_eq_left i.isLt,s.sampled_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem build_point : Path (sample s r i) 4 (built s r i) := by
  intro b
  let m := (sample s r i).before (vm p) Code.add b 3
  change Code.Entry.has _ (Code.resume 47 42 ((mapPoint (p := p) (s.z i)).map (·,m)))
  rw [mapPoint_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem push_point : Path (points s r i) 8
    (points s {r with terms := r.terms ++ [tensor s i]} (i.val+1)) := by
  refine ((read_point s r i).trans (build_point s r i)).trans (k := 3) ?_
  exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem point_steps (n : ℕ) (le : n ≤ p.t) :
    Path (points s r 0) (8*n) (points s (extended s r n) n) := by
  induction n with
  | zero =>
    rw [extended,portion_zero,List.append_nil]
    exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    have h : portion (tensor s) (n+1) = portion (tensor s) n ++ [tensor s ⟨n,le⟩] :=
      portion_step _ ⟨n,le⟩
    have eq : extended s r (n+1) =
        {extended s r n with terms := (extended s r n).terms ++ [tensor s ⟨n,le⟩]} := by
      simp only [extended,h,List.append_assoc]
    rw [Nat.mul_succ,eq]
    exact (ih (Nat.le_of_succ_le le)).trans (push_point s _ ⟨n,le⟩)

theorem points_done : Path (points s r p.t) 4 (powers s r 0) := by
  let e := frame s r 29 [(35,.iter p.t s.sampled p.t),(36,.absent)]
  have step : Path (points s r p.t) 1 e := by
    intro b
    let m := (points s r p.t).before (vm p) Code.add b 0
    change Code.Entry.has _ (Code.resume 36 29 (if p.t < p.t then
      some (.present (s.sampled p.t),m.write 35 (.iter p.t s.sampled (p.t+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def withPoints : R p := {r with terms := r.terms ++ s.terms}

theorem new_terms :
    Path (frame s r 10) (6+8*p.t+4) (powers s (withPoints s r) 0) := by
  have run := (zip_start s r).trans (point_steps s r _ le_rfl)
  have eq : extended s r p.t = withPoints s r := by
    rw [extended,portion_full]
    rfl
  rw [eq] at run
  exact run.trans (points_done _ _)

end Update

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
