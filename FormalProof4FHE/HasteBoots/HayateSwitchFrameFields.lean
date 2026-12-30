module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameBind

@[expose] public section
/-! Both transcript paths join before the parent index draw. The
child answers come from rounds[i+1], and the terminal table comes from
the proof field rather than an additional round. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
open Service
variable {H : Type} {srv : Service X H} {a : Args X} {h t : H}
variable {i : Nat} {s : Carry X}
variable {points child : Cell X}

def Carry.bound (s : Carry X) (a : Args X) (i : Nat) (child points : Cell X) : Live X :=
  (128,points)::s.child a i child

theorem child_answers (ok : Active srv a 116 ((139,points)::s.nonfinal a i) h t)
    (lt : i+1 < a.size) (fit : i+1 < 2^64) :
    ∃ x y u, srv.modify 21 s.tape [.word 6,(a.round (i+1)).answers.cell] h = some (x,y,u) ∧
      Active srv a 117 ((s.move y).bound a i (.present (a.stage (i+1)).cell) points) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((139,points)::s.nonfinal a i) h
  let v := before srv.vm 116 m
  have test : follow srv.vm 116 m 1 = resume 119 148
      (if (i+1)%2^64 < a.size then some ((a.round ((i+1)%2^64)).cell,v) else none) := by rfl
  rw [Nat.mod_eq_of_lt fit,ite_eq_left lt] at test
  let w := v.write 148 (a.round (i+1)).cell
  have enter : accepts srv.vm 119 w t := (redirect 1 test).mp run
  let p := site srv 119 w 1 123
  have jump : follow srv.vm 119 w 2 = resume 127 142
      (srv.update 21 69 [.word 6,(a.round (i+1)).answers.cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out enter jump
  let r := applyWrite p 142 69 x y u
  have joined : accepts srv.vm 117 (after srv.vm 127 r 1) t := (along 1 rfl).mp more
  exact ⟨x,y,u,eq,retain joined ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def emptyPoints : Cell X := .vector 0 (fun _ => .empty)

theorem last_fields (ok : Active srv a 109 (s.child a i .absent) h t) :
    ∃ x y u, srv.modify 21 s.tape [.word 12,a.last.cell] h = some (x,y,u) ∧
      Active srv a 117 ((s.move y).bound a i .absent emptyPoints) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (s.child a i .absent) h
  let p := site srv 109 m 1 111
  have jump : follow srv.vm 109 m 2 = resume 113 152
      (srv.update 21 69 [.word 12,a.last.cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  let r := applyWrite p 152 69 x y u
  have joined : accepts srv.vm 117 (after srv.vm 113 r 2) t := (along 2 rfl).mp more
  exact ⟨x,y,u,eq,retain joined ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem parent_indices (ok : Active srv a 117 (s.bound a i child points) h t) :
    ∃ x y u, srv.modify 32 s.tape [(a.stage i).cell] h = some (x,y,u) ∧
      Active srv a 121 ((158,x)::(s.move y).bound a i child points) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (s.bound a i child points) h
  let p := before srv.vm 117 m
  have jump : follow srv.vm 117 m 1 = resume 121 158
      (srv.update 32 69 [(a.stage i).cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
