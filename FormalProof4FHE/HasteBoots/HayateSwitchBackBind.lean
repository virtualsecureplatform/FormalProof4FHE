module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! Traverse the setup and root lookups and bind the correct field
vector for each of the two transcript branches. -/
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

namespace Back
variable {i : Nat} {s : Carry X}
variable {root buf : X} {points child : Cell X}

theorem next_root
    (lt : i < a.roots.len) (key : a.roots.get i = .custom root)
    (tail : Ensures srv a 110 ((136,.custom root)::s.binding a i) h t) :
    Ensures srv a 108 (s.nonfinal a i) h t := by
  intro b
  let m := frame a b (s.nonfinal a i) h
  let v := before srv.vm 108 m
  have jump : follow srv.vm 108 m 1 = resume 110 136
      (if i < a.roots.len then some (a.roots.get i,v) else none) := by rfl
  rw [ite_eq_left lt,key] at jump
  refine (redirect 1 jump).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem digest_view {x : Cell X} {u : H}
    (op : srv.read 29 [.custom root] h = some (x,u))
    (tail : Ensures srv a 112 ((134,x)::s.binding a i) u t) :
    Ensures srv a 110 ((136,.custom root)::s.binding a i) h t := by
  intro b
  let m := frame a b ((136,.custom root)::s.binding a i) h
  let p := before srv.vm 110 m
  have jump : follow srv.vm 110 m 1 = resume 112 134 (srv.plain 29 [.custom root] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bind_root {x y : Cell X} {u : H}
    (op : srv.modify 30 s.tape [.word 8,.custom buf] h = some (x,y,u))
    (tail : Ensures srv a 114 ((130,(a.stage (i+1)).cell)::(s.move y).nonfinal a i) u t) :
    Ensures srv a 112 ((134,.custom buf)::s.binding a i) h t := by
  intro b
  let m := frame a b ((134,.custom buf)::s.binding a i) h
  let p := before srv.vm 112 m
  have jump : follow srv.vm 112 m 1 = resume 114 131
      (srv.update 30 69 [.word 8,.custom buf] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_points {x y : Cell X} {u : H}
    (op : srv.modify 17 s.tape [(a.stage (i+1)).cell] h = some (x,y,u))
    (tail : Ensures srv a 116 ((139,x)::(s.move y).nonfinal a i) u t) :
    Ensures srv a 114 ((130,(a.stage (i+1)).cell)::s.nonfinal a i) h t := by
  intro b
  let m := frame a b ((130,(a.stage (i+1)).cell)::s.nonfinal a i) h
  let p := before srv.vm 114 m
  have jump : follow srv.vm 114 m 1 = resume 116 139
      (srv.update 17 69 [(a.stage (i+1)).cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem child_answers {x y : Cell X} {u : H}
    (lt : i+1 < a.size) (fit : i+1 < 2^64)
    (op : srv.modify 21 s.tape [.word 6,(a.round (i+1)).answers.cell] h = some (x,y,u))
    (tail : Ensures srv a 117 ((s.move y).bound a i (.present (a.stage (i+1)).cell) points) u t) :
    Ensures srv a 116 ((139,points)::s.nonfinal a i) h t := by
  intro b
  let m := frame a b ((139,points)::s.nonfinal a i) h
  let v := before srv.vm 116 m
  have test : follow srv.vm 116 m 1 = resume 119 148
      (if (i+1)%2^64 < a.size then some ((a.round ((i+1)%2^64)).cell,v) else none) := by rfl
  rw [Nat.mod_eq_of_lt fit,ite_eq_left lt] at test
  let w := v.write 148 (a.round (i+1)).cell
  refine (redirect 1 test).mpr ?_
  let p := site srv 119 w 1 123
  have jump : follow srv.vm 119 w 2 = resume 127 142
      (srv.update 21 69 [.word 6,(a.round (i+1)).answers.cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  refine (along (next := 117) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem last_fields {x y : Cell X} {u : H}
    (op : srv.modify 21 s.tape [.word 12,a.last.cell] h = some (x,y,u))
    (tail : Ensures srv a 117 ((s.move y).bound a i .absent emptyPoints) u t) :
    Ensures srv a 109 (s.child a i .absent) h t := by
  intro b
  let m := frame a b (s.child a i .absent) h
  let p := site srv 109 m 1 111
  have jump : follow srv.vm 109 m 2 = resume 113 152
      (srv.update 21 69 [.word 12,a.last.cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  refine (along (next := 117) 2 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem parent_indices {x y : Cell X} {u : H}
    (op : srv.modify 32 s.tape [(a.stage i).cell] h = some (x,y,u))
    (tail : Ensures srv a 121 ((158,x)::(s.move y).bound a i child points) u t) :
    Ensures srv a 117 (s.bound a i child points) h t := by
  intro b
  let m := frame a b (s.bound a i child points) h
  let p := before srv.vm 117 m
  have jump : follow srv.vm 117 m 1 = resume 121 158
      (srv.update 32 69 [(a.stage i).cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
