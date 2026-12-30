module
public import FormalProof4FHE.HasteBoots.HayateSwitchExpandStep

@[expose] public section
/-! The write through index_mut preserves the old low cell until the
subtraction. The range iterator stops after visiting the original half. -/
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

namespace Expansion
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


namespace Round

variable (q : Round) {i : ℕ}

theorem upper_store (h : i < q.n) : Path (q.high i) 1 (q.low i) := by
  intro b
  let m := (q.high i).before vm Code.equality b 0
  have data : m.slots 2 = .vector (q.n*2) (q.upper i) := by
    change (Cell.vector (q.n*2) (q.buf i)).replace [i+q.n] (.custom (q.prod i)) = _
    rw [Cell.replace,ite_eq_left (show i+q.n < q.n*2 by omega)]
    rfl
  have hit : access m 2 i = some (.subptr 2 [i],m) := by
    rw [access,data]
    exact ite_eq_left (show i < q.n*2 by omega)
  change Code.Entry.has _ (Code.resume 44 27 (access m 2 i))
  rw [hit]
  exact ⟨rfl,rfl,data,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem subtract_eq (h : i < q.n) (m : State)
    (data : m.slots 2 = .vector (q.n*2) (q.upper i)) :
    subtract m 2 i (q.prod i) =
      some (.empty,m.write 2 (.vector (q.n*2) (q.buf (i+1)))) := by
  have old : q.upper i i = .custom (q.f i) := by
    rw [upper,put,ite_eq_right (show i ≠ i+q.n by omega),buf,old_value _ _ i h]
  rw [subtract,data]
  dsimp only
  rw [ite_eq_left (show i < q.n*2 by omega),old]
  have both : put (q.upper i) i (q.f i - q.prod i) = q.buf (i+1) :=
    two_stores _ _ _ h
  dsimp only
  rw [both]

theorem lower_store (h : i < q.n) : Path (q.low i) 2 (q.loop (i+1)) := by
  let e := q.frame 28 (i+1) (q.buf (i+1))
  have step : Path (q.low i) 1 e := by
    intro b
    let m := (q.low i).before vm Code.equality b 0
    change Code.Entry.has _ (Code.resume 42 28 (subtract m 2 i (q.prod i)))
    rw [subtract_eq q h m rfl]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem step (cap : q.n*2 < 2^64) (h : i < q.n) :
    Path (q.loop i) 8 (q.loop (i+1)) :=
  ((((q.more h).trans (q.fetch h)).trans (q.multiply h cap)).trans
    (q.upper_store h)).trans (q.lower_store h)

theorem steps (cap : q.n*2 < 2^64) (i : ℕ) (le : i ≤ q.n) :
    Path (q.loop 0) (8*i) (q.loop i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (q.step cap le)

def done : Entry :=
  ⟨11,[(2,.vector (q.n*2) (q.buf q.n)),(8,q.rest)],()⟩

theorem last : Path (q.loop q.n) 3 q.done := by
  let e := q.frame 21 q.n (q.buf q.n) [(25,.absent)]
  have step : Path (q.loop q.n) 1 e := by
    intro b
    let m := (q.loop q.n).before vm Code.equality b 0
    change Code.Entry.has _ (Code.resume 25 21
      (if q.n < q.n then some (.present (.word q.n),m.write 24 (.iter q.n Cell.word (q.n+1)))
       else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩

end Round

end Expansion

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
