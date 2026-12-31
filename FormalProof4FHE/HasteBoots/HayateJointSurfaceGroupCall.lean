module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupLoaded

@[expose] public section
/-! Run the trait adapter that takes the three slices from the very proof passed to verify_deferred. It preserves the six arguments of the witness scan. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
open NativeBatch.Engine
open NativeRootMessage (Digest)
namespace Raw.Group
open Vectors (Descriptors)
open Notice.Borrow (loop)
variable (e : HayateDelayed.Plan) (late : ℕ)

def helper : Code Item Unit :=
  ⟨witnessGroup,NativeBatch.Engine.empty,fun id args m => match id,args with
    | 432,[x] | 433,[x] => some (x,m)
    | 434,[a,b,c,r,k,l] =>
      (code.normal ⟨0,[(1,a),(2,b),(3,c),(4,r),(5,k),(6,l)],()⟩).map fun x => (x.1,m)
    | _,_ => none⟩

def entry (a : Job Item) : Point :=
  ⟨0,[(1,a.params),(2,a.proof),(3,.word e.early),(4,.word e.keys),(5,.word late)],()⟩

variable {r : ℕ} {p : HayateReadRows.Plan r} (c : Context p)
def accepts := helper.normal (entry e late c.job) = some (.flag true,())

theorem slices (b : Bank Item) :
    helper.run (entry e late c.job) b 4 =
      Source.resume 8 0 ((code.normal (load c.pf.directory e late).start).map
        (fun x => (x.1,helper.before (entry e late c.job) b 3 6))) := rfl

theorem adapter_iff :
    accepts e late c ↔ loop c.pf.directory e late := by
  rw [accepts,Code.normal_iff,← witness_iff]
  cases eq : code.normal (load c.pf.directory e late).start with
  | none =>
    have stop := slices e late c (fun _ => .empty)
    rw [eq] at stop
    exact iff_of_false (Code.stopped stop) (by simp)
  | some z =>
    obtain ⟨v,⟨⟩⟩ := z
    have endAt (b : Bank Item) : helper.run (entry e late c.job) b 5 = .returned v () := by
      change helper.vm.next helper.body (helper.run (entry e late c.job) b 4) = _
      rw [slices,eq]
      rfl
    exact (Code.ends 5 endAt _).trans (by simp)

end Raw.Group

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
