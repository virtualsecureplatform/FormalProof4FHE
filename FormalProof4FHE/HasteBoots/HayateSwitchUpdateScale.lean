module
public import FormalProof4FHE.HasteBoots.HayateSwitchUpdateCalls

@[expose] public section
/-! Scale the existing residual, including every old tensor and
every old power. Bounds and mutable projections are checked at each step. -/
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

def start : R p := {r with scale := s.β none * r.scale}

theorem scale_start : Path (frame s r 0) 4 (tensors s (start s r) 0) := by
  have step : Path (frame s r 0) 2 (frame s (start s r) 4) := by
    intro b
    let m := (frame s r 0).before (vm p) Code.add b 1
    change Code.Entry.has _ (Code.resume 5 4 (calls (· * ·) 111 [.subptr owner [1],s.element 0] m))
    rw [s.head]
    refine ⟨rfl,?_,rfl,rfl,rfl,rfl,trivial⟩
    change {r with scale := r.scale * s.β none} = _
    rw [mul_comm]
    rfl
  exact step.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


def samples (i : ℕ) : R p :=
  {r with terms := r.terms.modify i (scaleTerm (p := p) (s.β none))}

theorem tensors_step {i : ℕ} (h : i < r.terms.length) :
    Path (tensors s r i) 5 (tensors s (samples s r i) (i+1)) := by
  let e := frame s r 9 [(13,.iter r.terms.length tsAt (i+1)),(14,.present (tsAt i))]
  have take : Path (tensors s r i) 1 e := by
    intro b
    let m := (tensors s r i).before (vm p) Code.add b 0
    change Code.Entry.has _ (Code.resume 14 9 (if i < r.terms.length then
      some (.present (tsAt i),m.write 13 (.iter r.terms.length tsAt (i+1)))
      else some (.absent,m)))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  let f := frame s (samples s r i) 20 [(13,.iter r.terms.length tsAt (i+1))]
  have act : Path e 3 f := by
    intro b
    let m := e.before (vm p) Code.add b 2
    change Code.Entry.has _ (Code.resume 19 20
      (calls (· * ·) 111 [.subptr owner [2,i,0],s.element 0] m))
    rw [s.head]
    change Code.Entry.has _ (Code.resume 19 20
      (if i < r.terms.length then change m (samples s r i) else none))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine (take.trans act).trans (k := 1) fun b => ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.iter r.terms.length (tsAt (p := p)) (i+1) =
    Cell.iter (r.terms.modify i (scaleTerm (p := p) (s.β none))).length tsAt (i+1)
  rw [List.length_modify]

theorem tensors_done : Path (tensors s r r.terms.length) 2 (frame s r 10) := by
  let n := r.terms.length
  let e := frame s r 9 [(13,.iter n tsAt n),(14,.absent)]
  have step : Path (tensors s r r.terms.length) 1 e := by
    intro b
    let m := (tensors s r n).before (vm p) Code.add b 0
    change Code.Entry.has _ (Code.resume 14 9 (if n < n then
      some (.present (tsAt n),m.write 13 (.iter n tsAt (n+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


def progressions (i : ℕ) : R p :=
  {r with powers := r.powers.modify i (scalePower (s.β none))}

theorem powers_step {i : ℕ} (h : i < r.powers.length) :
    Path (powers s r i) 5 (powers s (progressions s r i) (i+1)) := by
  let e := frame s r 40 [(55,.iter r.powers.length usAt (i+1)),(56,.present (usAt i))]
  have take : Path (powers s r i) 1 e := by
    intro b
    let m := (powers s r i).before (vm p) Code.add b 0
    change Code.Entry.has _ (Code.resume 56 40 (if i < r.powers.length then
      some (.present (usAt i),m.write 55 (.iter r.powers.length usAt (i+1)))
      else some (.absent,m)))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  let f := frame s (progressions s r i) 54 [(55,.iter r.powers.length usAt (i+1))]
  have act : Path e 3 f := by
    intro b
    let m := e.before (vm p) Code.add b 2
    change Code.Entry.has _ (Code.resume 61 54
      (calls (· * ·) 111 [.subptr owner [3,i,1],s.element 0] m))
    rw [s.head]
    change Code.Entry.has _ (Code.resume 61 54
      (if i < r.powers.length then change m (progressions s r i) else none))
    rw [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine (take.trans act).trans (k := 1) fun b => ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.iter r.powers.length (usAt (p := p)) (i+1) =
    Cell.iter (r.powers.modify i (scalePower (s.β none))).length usAt (i+1)
  rw [List.length_modify]

theorem powers_done : Path (powers s r r.powers.length) 2 (frame s r 43) := by
  let n := r.powers.length
  let e := frame s r 40 [(55,.iter n usAt n),(56,.absent)]
  have step : Path (powers s r r.powers.length) 1 e := by
    intro b
    let m := (powers s r n).before (vm p) Code.add b 0
    change Code.Entry.has _ (Code.resume 56 40 (if n < n then
      some (.present (usAt n),m.write 55 (.iter n usAt (n+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Update

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
