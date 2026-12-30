module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFields
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameCleanup

@[expose] public section
/-! An accepting run must authenticate the current root, using the
parent indices and the base flag exactly at stage zero. The same indices
are used to read the symbols and assemble the claims. -/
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
variable {points child : Cell X} {ids : X}

def Carry.selected (s : Carry X) (a : Args X) (i : Nat) (child points : Cell X) (ids : X) :=
  (158,Cell.custom ids)::s.bound a i child points

theorem authenticate (ok : Active srv a 121 (s.selected a i child points ids) h t) :
    ∃ u, srv.read 34 [(a.round i).opening,(a.stage i).cell,.custom s.root,
      .custom ids,.flag (decide (i = 0))] h = some (.flag true,u) ∧
      Active srv a 132 (s.selected a i child points ids) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (s.selected a i child points ids) h
  let p := site srv 121 m 1 126
  have jump : follow srv.vm 121 m 2 = resume 130 161 (srv.plain 34
      [(a.round i).opening,(a.stage i).cell,.custom s.root,.custom ids,.flag (decide (i = 0))] p) :=
    rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  let n := applyRead p 161 x u
  have branch : follow srv.vm 130 n 1 = testCell x n 132 133 := by
    cases x <;> rfl
  rcases test_cases more branch with ⟨rfl,pass⟩ | ⟨_,fail⟩
  · exact ⟨u,eq,retain pass ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  exact False.elim (no_auth fail)

theorem read_symbols (ok : Active srv a 132 (s.selected a i child points ids) h t) :
    ∃ x u, srv.read 35 [(a.round i).opening,.custom ids,
      .custom s.rows,.flag (decide (i = 0))] h = some (x,u) ∧
      Active srv a 139 ((172,x)::s.selected a i child points ids) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (s.selected a i child points ids) h
  let p := site srv 132 m 2 136
  have jump : follow srv.vm 132 m 3 = resume 139 172 (srv.plain 35
      [(a.round i).opening,.custom ids,.custom s.rows,.flag (decide (i = 0))] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem missing (ok : Active srv a 139 ((172,.absent)::s.selected a i child points ids) h t) :
    False := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((172,.absent)::s.selected a i child points ids) h
  have fail : accepts srv.vm 146 (after srv.vm 139 m 2) t := (along 2 rfl).mp run
  exact no_values fail

theorem claims {v : Cell X}
    (ok : Active srv a 139 ((172,.present v)::s.selected a i child points ids) h t) :
    ∃ x u, srv.read 36 [s.value,s.points,(a.round i).answers.cell,
      .custom s.rows,.custom ids,v] h = some (x,u) ∧
      Active srv a 157 ((185,x)::s.bound a i child points) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((172,.present v)::s.selected a i child points ids) h
  let p := site srv 139 m 4 154
  have jump : follow srv.vm 139 m 5 = resume 157 185
      (srv.plain 36 [s.value,s.points,(a.round i).answers.cell,.custom s.rows,.custom ids,v] p) :=
    rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
