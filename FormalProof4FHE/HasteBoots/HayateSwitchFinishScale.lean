module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishView

@[expose] public section
/-! Trace Cow::into_owned, the in-place scaling loop and allocation of the scratch vector. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (w : Work)
variable (i : ℕ)

theorem prepare : Path w.initial 3 (w.scaling 0) := by
  have eq : scale w.x w.f 0 = w.f := by funext j; simp [scale]
  rw [scaling,eq]
  exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem scale_step (h : i < w.k) : Path (w.scaling i) 4 (w.scaling (i+1)) := by
  let e : Frame := ⟨13,[(1,w.input),(2,arr w.k (scale w.x w.f i)),
    (6,.iter w.k (ptr 2) (i+1)),(7,.present (ptr 2 i))],()⟩
  have take : Path (w.scaling i) 1 e := by
    intro b
    let m := (w.scaling i).before vm Code.finish b 0
    change Code.Entry.has _ (Code.resume 7 13 (if i < w.k then
      some (.present (ptr 2 i),m.write 6 (.iter w.k (ptr 2) (i+1))) else some (.absent,m)))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have write : Path e 2 (w.scaling (i+1) 18) := by
    intro b
    let m := e.before vm Code.finish b 1
    change Code.Entry.has _ (Code.resume 12 18 (update m 2 i (· * w.x)))
    rw [scale_eq w.x w.f _ h _ rfl]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (take.trans write).trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem scale_cells (le : i ≤ w.k) : Path (w.scaling 0) (4*i) (w.scaling i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (w.scale_step i le)

theorem scale_end : Path (w.scaling w.k) 7 (w.terms 0) := by
  let e := w.scaling w.k 13 [(7,.absent)]
  have done : Path (w.scaling w.k) 1 e := by
    intro b
    let m := (w.scaling w.k).before vm Code.finish b 0
    change Code.Entry.has _ (Code.resume 7 13 (if w.k < w.k then
      some (.present (ptr 2 w.k),m.write 6 (.iter w.k (ptr 2) (w.k+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact done.trans (k := 6) fun _ => ⟨rfl,rfl,rfl,w.scale_full,rfl,rfl,trivial⟩

theorem scale_path : Path w.initial (3+4*w.k+7) (w.terms 0) :=
  (w.prepare.trans (w.scale_cells _ le_rfl)).trans w.scale_end

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
