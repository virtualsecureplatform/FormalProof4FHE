module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! A positive authentication result and a present symbol vector
take the frame to the claims site with both move flags cleared. -/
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
variable {points child : Cell X} {ids : X}

theorem authenticate {u : H}
    (op : srv.read 34 [(a.round i).opening,(a.stage i).cell,.custom s.root,
      .custom ids,.flag (decide (i = 0))] h = some (.flag true,u))
    (tail : Ensures srv a 132 (s.selected a i child points ids) u t) :
    Ensures srv a 121 (s.selected a i child points ids) h t := by
  intro b
  let m := frame a b (s.selected a i child points ids) h
  let p := site srv 121 m 1 126
  have jump : follow srv.vm 121 m 2 = resume 130 161 (srv.plain 34
      [(a.round i).opening,(a.stage i).cell,.custom s.root,.custom ids,.flag (decide (i = 0))] p) :=
    rfl
  refine (plain_step srv jump op).mpr ?_
  refine (along (next := 132) 1 rfl).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read_symbols {x : Cell X} {u : H}
    (op : srv.read 35 [(a.round i).opening,.custom ids, .custom s.rows,.flag (decide (i = 0))] h = some (x,u))
    (tail : Ensures srv a 139 ((172,x)::s.selected a i child points ids) u t) :
    Ensures srv a 132 (s.selected a i child points ids) h t := by
  intro b
  let m := frame a b (s.selected a i child points ids) h
  let p := site srv 132 m 2 136
  have jump : follow srv.vm 132 m 3 = resume 139 172 (srv.plain 35
      [(a.round i).opening,.custom ids,.custom s.rows,.flag (decide (i = 0))] p) := by rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem claims {v : Cell X} {x : Cell X} {u : H}
    (op : srv.read 36 [s.value,s.points,(a.round i).answers.cell,
      .custom s.rows,.custom ids,v] h = some (x,u))
    (tail : Ensures srv a 157 ((185,x)::s.bound a i child points) u t) :
    Ensures srv a 139 ((172,.present v)::s.selected a i child points ids) h t := by
  intro b
  let m := frame a b ((172,.present v)::s.selected a i child points ids) h
  let p := site srv 139 m 4 154
  have jump : follow srv.vm 139 m 5 = resume 157 185
      (srv.plain 36 [s.value,s.points,(a.round i).answers.cell,.custom s.rows,.custom ids,v] p) :=
    rfl
  refine (plain_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
