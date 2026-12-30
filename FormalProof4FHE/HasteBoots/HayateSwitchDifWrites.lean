module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifRead

@[expose] public section
/-! Store both WHIR butterfly outputs in the original, disjoint
buffers. Every read uses the old lane at the cursor, and every earlier
lane retains its already-computed value. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Buffers

namespace Lanes

namespace Task

variable (q : Task) (i : ℕ)

def computed := q.frame i 13 [(22,.pair (base (q.left i)) (base (q.right i)))]
def toLeft := q.frame i 15 [(21,base (q.right i)),(36,base (q.left i)),(37,.word i)]
def toRight : Frame Unit :=
  ⟨17,[(41,base (q.right i)),(42,.word i),(1,.ptr 46),(2,.ptr 47),
       (3,Powers.partialVec q.w 16),(4,.word 0),(5,.word q.stride),
       (6,.absent),(7,.word i),(46,vec q.half (patch (i+1) q.l q.left)),
       (47,vec q.half (patch i q.r q.right))],()⟩

theorem apply_lane (lt : i < q.half) :
    Code.Path vm body (q.boundR i) 1 (q.computed i) := by
  intro b
  let m := (q.boundR i).before vm body b 0
  change Code.Entry.has _ (Code.resume 22 13
    ((butterfly .absent (base (q.l i))
        (if i < q.half then cells (patch i q.r q.right) i else .empty)
        (q.tw i)).map (·,m)))
  rw [pick i lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem can_write (lt : i < q.half) :
    Code.Path vm body (q.computed i) 1 (q.toLeft i) := by
  intro b
  let m := (q.computed i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.half) 15)
  rw [guard_ok _ lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_left (lt : i < q.half) :
    Code.Path vm body (q.toLeft i) 1 (q.toRight i) := by
  intro b
  let m := (q.toLeft i).before vm body b 0
  change Code.Entry.has _ (guard m (i < q.half) 17)
  rw [guard_ok _ lt]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  exact overwrite i lt _ _

theorem write_right (eq : q.half*q.stride = 16) (lt : i < q.half) :
    Code.Path vm body (q.toRight i) 1 (q.frame (i+1) 1) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,?_,trivial⟩
  · have h := q.size eq
    exact congrArg Cell.word (Nat.mod_eq_of_lt (show i+1 < 2^64 by omega))
  · exact overwrite i lt _ _

theorem step (eq : q.half*q.stride = 16) (lt : i < q.half) :
    Code.Path vm body (q.frame i 1) 9 (q.frame (i+1) 1) :=
  ((((((q.first i lt).trans (q.check_twiddle i eq lt)).trans
    (q.check_left i eq lt)).trans (q.check_right i lt)).trans (q.apply_lane i lt)).trans
    (q.can_write i lt)).trans ((q.write_left i lt).trans (q.write_right i eq lt))

theorem loop (eq : q.half*q.stride = 16) (hi : i ≤ q.half) :
    Code.Path vm body (q.frame 0 1) (i*9) (q.frame i 1) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (q.step i eq hi)

end Task

end Lanes

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
