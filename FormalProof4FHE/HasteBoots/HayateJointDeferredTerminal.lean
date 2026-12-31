module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredOpen

@[expose] public section
/-! Join the two terminal calculations at the equality test.
An unequal sum exits before the seed and opening are computed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Deferred

def final (u : Ready X) (t : Cell X) (z : Slice X) (sum computed : Cell X) :=
  (196,computed)::(167,sum)::(166,z.cell)::u.live t

def readySeed (u : Ready X) (t : Cell X) (z : Slice X) := (166,z.cell)::u.live t

def emptySlice : Cell X := .vector 0 fun _ => .empty

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)

variable (z support : Slice X) (sum : Cell X) (weights : Slice X)

variable (computed : Cell X) (stop : Nat)

theorem plain_terminal :
    reads srv ⟨109,weighted u t z support sum weights,h⟩ 33
      [support.cell,weights.cell,.flag false,emptySlice,u.a.targets.cell] 120
      (final u t z sum) :=
  reading 3 118 196 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem lift_terminal (opened : Slice X) :
    reads srv ⟨117,(201,opened.cell)::(199,.word stop)::weighted u t z support sum weights,h⟩ 33
      [support.cell,weights.cell,.flag true,opened.cell,emptySlice] 130 (final u t z sum) :=
  reading 4 127 196 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem plain_end :
    (program srv).leads ⟨120,final u t z sum computed,h⟩ ⟨123,final u t z sum computed,h⟩ :=
  Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem lift_end :
    (program srv).leads ⟨130,final u t z sum computed,h⟩ ⟨123,final u t z sum computed,h⟩ :=
  Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem compare :
    reads srv ⟨123,final u t z sum computed,h⟩ 34 [computed,sum] 126
      (fun x => (239,x)::readySeed u t z) :=
  reading 0 123 239 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem wrong_sum :
    fails (program srv) ⟨126,(239,.flag true)::readySeed u t z,h⟩ :=
  err srv h _ _ 14 (fun _ => ⟨_,rfl⟩)

theorem equal_sum :
    (program srv).leads ⟨126,(239,.flag false)::readySeed u t z,h⟩
      ⟨129,readySeed u t z,h⟩ :=
  Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
