module
public import FormalProof4FHE.HasteBoots.HayateJointHead

@[expose] public section
/-! Track the concrete zip iterator through the extension scan.
The first member of each pair starts at stage one while the extension
polynomials start at index zero. -/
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

namespace JointVM

namespace Inputs

variable (a : Inputs X)

def limit : Nat := min a.links a.size

def pairAt (i : Nat) : Cell X := .pair (a.stage (1+i)).cell (a.round i).cell

def checkAt (i : Nat) :=
  (a.round i).answers.len = (a.stage (1+i)).samples * (a.stage (1+i)).rows % 2^64 ∧
  (a.round i).polys.len = (a.stage (1+i)).rows.log2

def scan (i : Nat) : Live X := (69,.iter a.limit a.pairAt i)::a.header

def scanning (i : Nat) (h : H) : Site X H := ⟨70,a.scan i,h⟩

def roundAt (i pc : Nat) (h : H) : Site X H :=
  let rest := (74,(a.stage (1+i)).cell)::(75,(a.round i).cell)::a.scan (i+1)
  match pc with
  | 74 => ⟨74,(70,.present (a.pairAt i))::a.scan (i+1),h⟩
  | 82 => ⟨82,rest,h⟩
  | _ => ⟨92,(83,.word (a.round i).polys.len)::
      (86,.word (a.stage (1+i)).rows.log2)::a.scan (i+1),h⟩

end Inputs

variable (srv : Service X H) (a : Inputs X) (h : H)


theorem scan_start : (program srv).leads (a.before 61 h) (a.scanning 0 h) := by
  exact Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem testNext (i : Nat) :
    let m := fun b => (program srv).before (a.scanning i h) b 0 70
    ∀ b, (program srv).run (a.scanning i h) b 1 = resume 72 70 (if i < a.limit
      then some (.present (a.pairAt i),(m b).write 69 (.iter a.limit a.pairAt (i+1)))
      else some (.absent,m b)) := by
  exact fun _ => rfl

theorem scan_end (i : Nat) (stop : ¬ i < a.limit) :
    (program srv).leads (a.scanning i h) (a.before 73 h) := by
  let m := fun b => (program srv).before (a.scanning i h) b 0 70
  let s : Site X H := ⟨72,(70,.absent)::a.header,h⟩
  have step (b : Bank X) := testNext srv a h i b
  simp only [ite_eq_right stop] at step
  have visit : (program srv).leads (a.scanning i h) s :=
    Code.hop 1 (m := fun b => (m b).write 70 .absent) step (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact visit.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem scan_one (i : Nat) (more : i < a.limit) :
    (program srv).leads (a.scanning i h) (a.roundAt i 74 h) := by
  let m := fun b => (program srv).before (a.scanning i h) b 0 70
  let s : Site X H := ⟨72,(70,.present (a.pairAt i))::a.scan (i+1),h⟩
  have step (b : Bank X) := testNext srv a h i b
  simp only [ite_eq_left more] at step
  have visit : (program srv).leads (a.scanning i h) s :=
    Code.hop 1 (m := fun b => ((m b).write 69 (.iter a.limit a.pairAt (i+1))).write 70
      (.present (a.pairAt i))) step (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact visit.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
