module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageTile

@[expose] public section
/-! The zip and enumerate path dispatches the extracted sparse
tile closure. On exhaustion the caller returns to the shared stage
increment with the full updated buffer. -/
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
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top

namespace Round

variable (q : Round) (v : Row) (i : ℕ)

def zipped := q.here v i 87
  [(82,.present (.pair (tileDesc (q.addr i) q.a) (tileDesc (q.addr i+q.h) q.a)))]

theorem zip : Path (q.right v i) 3 (q.zipped v i) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem publish (lt : i < q.c) (le : q.a ≤ q.h) (small : q.a < 2^64)
    (pad : Zeros q.a q.len q.c v) :
    Path (q.zipped v i) 2 (q.current v (i+1)) := by
  intro b
  let m := (q.zipped v i).before (vm ops) body b 0
  have e : (vm ops).run body ((q.zipped v i).start b) 1 =
      Code.resume 81 88 ((if q.a = q.a then
        tiles (q.addr i) (q.addr i+q.h) q.a q.w (q.pending v i) else none).map
          (fun u => (.absent,{m with state := u}))) := rfl
  have done : tiles (q.addr i) (q.addr i+q.h) q.a q.w (q.pending v i) =
      some (q.pending v (i+1)) :=
    Parallel.tiled_layer le small q.w v i (pad i lt)
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left rfl,done]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem iterate (lt : i < q.c) (le : q.a ≤ q.h) (small : q.a < 2^64)
    (pad : Zeros q.a q.len q.c v) :
    Path (q.current v i) 11 (q.current v (i+1)) :=
  (((((q.take_chunk v i lt).trans (q.split v i)).trans (q.prefix_l v i le)).trans
    (q.prefix_r v i le)).trans (q.zip v i)).trans (q.publish v i lt le small pad)

theorem tiled (hi : i ≤ q.c) (le : q.a ≤ q.h) (small : q.a < 2^64)
    (pad : Zeros q.a q.len q.c v) :
    Path (q.current v 0) (i*11) (q.current v i) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (q.iterate v i hi le small pad)

theorem exhausted :
    Path (q.current v q.c) 3 (q.frame (q.output v) 63) := by
  intro b
  let m := (q.current v q.c).before (vm ops) body b 0
  have e : (vm ops).run body ((q.current v q.c).start b) 1 =
      Code.resume 71 68 (if q.c < q.c then
        some (.present (Sweep.item 0 q.len q.c),m.write 70 (q.chunks (q.c+1)))
      else some (.absent,m)) := rfl
  rw [show (3 : ℕ) = 1+2 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl q.c)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run

theorem few (lt : q.e < q.t) (large : 64 ≤ q.h) (few : q.c < 4)
    (le : q.a ≤ q.h) (small : q.a < 2^64) (pad : Zeros q.a q.len q.c v) :
    Path (q.initial v) (16+q.c*11) (q.final v) := by
  have e := q.branch v lt large
  rw [decide_eq_true le] at e
  have d := q.low_branch v (by omega)
  rw [low,decide_eq_false (show ¬ q.c ≥ 4 by omega)] at d
  have path := ((e.trans d).trans (q.begin_chunks v (by omega))).trans
    (q.tiled v q.c le_rfl le small pad)
  rw [show 16+q.c*11 = 10+q.c*11+3+3 by omega]
  exact (path.trans (q.exhausted v)).trans (q.advance_sparse v le)

end Round

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
