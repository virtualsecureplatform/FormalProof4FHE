module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifWrites

@[expose] public section
/-! The two buffers returned by the extracted small DIF loop.
The final assertion identifies its next transition with an actual
return of the MIR body. -/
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


def args (stride : ℕ) (tw : V) : List V :=
  [.ptr 46,.ptr 47,tw,.word 0,.word stride,.absent]

def run (h s : ℕ) (tw : V) (l r : Row) :=
  Buffers.invoke (engine sourceFields) body (1+(h*9+2)) (args s tw) (vec h l) (vec h r) ()

def lanes (h s : ℕ) (tw : V) (l r : Row) : Option (Row × Row) := do
  let (_, .vector _ a, .vector _ b, _) ← run h s tw l r | none
  pure (read a,read b)

namespace Task

variable (q : Task)

def finalL := patch q.half q.l q.left
def finalR := patch q.half q.r q.right

theorem run_eq (eq : q.half*q.stride = 16) :
    run q.half q.stride (Powers.partialVec q.w 16) q.l q.r =
      some (.absent,vec q.half q.finalL,vec q.half q.finalR,()) := by
  obtain ⟨b,h⟩ := Code.Entry.restart q.enter
  obtain ⟨c,u⟩ := Code.Entry.restart (q.loop q.half eq le_rfl b)
  rw [run,sourceFields_eq]
  change Buffers.both vm body (vm.run body q.initial (1+(q.half*9+2))) = _
  rw [Machine.run_add,h,Machine.run_add,u]
  let e := q.frame q.half 1
  let m := e.before vm body c 1
  have done : vm.run body (e.start c) 2 =
      Progress.atBlock (if decide (q.half < q.half) then 4 else 5) m := rfl
  rw [done,decide_eq_false (lt_irrefl q.half)]
  rfl

theorem lanes_eq (eq : q.half*q.stride = 16) :
    lanes q.half q.stride (Powers.partialVec q.w 16) q.l q.r =
      some (q.finalL,q.finalR) := by
  rw [lanes,q.run_eq eq]
  rfl

theorem executed (eq : q.half*q.stride = 16) :
    (engine sourceFields).run body q.initial (1+(q.half*9+2)+1) = .returned .absent () :=
  Buffers.executed (p := body) (args := q.params) (l := vec q.half q.l)
    (r := vec q.half q.r) (q.run_eq eq)

end Task

end Lanes

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
