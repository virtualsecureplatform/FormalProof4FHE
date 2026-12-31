module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredTerminal

@[expose] public section
/-! The claim used by Code::verify contains exactly the seed,
resolved groups, sumcheck point and submitted targets. The payload of
the authentication field is passed without reconstruction. -/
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

def claim (u : Ready X) (key : X) (z : Slice X) : Cell X := .data 0 fun
  | 0 => .custom key
  | 1 => u.groups.cell
  | 2 => z.cell
  | 3 => u.a.targets.cell
  | _ => .empty

def arguments (u : Ready X) (t : Cell X) (z : Slice X) (key : X) :=
  (243,Cell.custom key)::readySeed u t z

def afterOpening (p t r : Cell X) : Live X := [(274,r),(12,t),(2,.ptr 320),(320,p)]

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)


variable (z : Slice X) (key : X)

def Ready.objects (u : Ready X) (dir auth : Cell X) : Ready X :=
  {u with a := {u.a with directory := dir,auth := auth}}

theorem Ready.restore_objects (dir auth : Cell X) (d : u.a.directory = dir) (r : u.a.auth = auth) :
    u.objects dir auth = u := by rw [← d,← r]; rfl

theorem seed {dir : Nat → Cell X} (own : u.a.directory = .data 0 dir) :
    writes srv ⟨129,readySeed u t z,h⟩ 36 t
      [u.a.directory,z.cell,u.a.targets.cell] 135
      (fun x y => (243,x)::readySeed u y z) :=
  by
  rw [← u.restore_objects _ _ own rfl]
  exact writing 2 134 243 12 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem make_claim (b : Bank X) :
    ((program srv).before ⟨135,arguments u t z key,h⟩ b 4 139).slots 256 = claim u key z := by
  unfold claim
  refine congrArg (Cell.data 0) ?_
  funext i
  rcases i with _|(_|(_|(_|_))) <;> rfl

theorem verify {auth : Nat → Cell X} (own : u.a.auth = .data 0 auth) :
    reads srv ⟨135,arguments u t z key,h⟩ 39
      [.custom u.a.code,claim u key z,u.a.auth] 140 (afterOpening u.parent t) := by
  rw [← u.restore_objects _ _ rfl own]
  refine reading 4 139 274 ?_ (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  rw [← make_claim srv (u.objects _ (.data 0 auth)) h t z key b]
  rfl

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
