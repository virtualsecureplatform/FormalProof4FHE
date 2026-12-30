module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameChild

@[expose] public section
/-! The child root comes from roots[i]. The borrow for bind is
the existing transcript receiver. Its successor is used for child samples. -/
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
variable {root buf : X}

def Carry.nonfinal (s : Carry X) (a : Args X) (i : Nat) :=
  s.child a i (.present (a.stage (i+1)).cell)

def Carry.binding (s : Carry X) (a : Args X) (i : Nat) : Live X :=
  (132,.ptr 69)::(130,(a.stage (i+1)).cell)::s.nonfinal a i

def Carry.move (s : Carry X) (tape : Cell X) := {s with tape}

theorem next_root (ok : Active srv a 108 (s.nonfinal a i) h t) (lt : i < a.roots.len)
    (key : a.roots.get i = .custom root) :
    Active srv a 110 ((136,.custom root)::s.binding a i) h t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (s.nonfinal a i) h
  let v := before srv.vm 108 m
  have jump : follow srv.vm 108 m 1 = resume 110 136
      (if i < a.roots.len then some (a.roots.get i,v) else none) := by rfl
  rw [ite_eq_left lt,key] at jump
  have enter : accepts srv.vm 110 (v.write 136 (.custom root)) t := (redirect 1 jump).mp run
  exact retain enter ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem digest_view (ok : Active srv a 110 ((136,.custom root)::s.binding a i) h t) :
    ∃ x u, srv.read 29 [.custom root] h = some (x,u) ∧
      Active srv a 112 ((134,x)::s.binding a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((136,.custom root)::s.binding a i) h
  let p := before srv.vm 110 m
  have jump : follow srv.vm 110 m 1 = resume 112 134 (srv.plain 29 [.custom root] p) := by rfl
  obtain ⟨x,u,eq,more⟩ := read_out run jump
  exact ⟨x,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem bind_root (ok : Active srv a 112 ((134,.custom buf)::s.binding a i) h t) :
    ∃ x y u, srv.modify 30 s.tape [.word 8,.custom buf] h = some (x,y,u) ∧
      Active srv a 114 ((130,(a.stage (i+1)).cell)::(s.move y).nonfinal a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((134,.custom buf)::s.binding a i) h
  let p := before srv.vm 112 m
  have jump : follow srv.vm 112 m 1 = resume 114 131
      (srv.update 30 69 [.word 8,.custom buf] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem child_points (ok : Active srv a 114 ((130,(a.stage (i+1)).cell)::s.nonfinal a i) h t) :
    ∃ x y u, srv.modify 17 s.tape [(a.stage (i+1)).cell] h = some (x,y,u) ∧
      Active srv a 116 ((139,x)::(s.move y).nonfinal a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((130,(a.stage (i+1)).cell)::s.nonfinal a i) h
  let p := before srv.vm 114 m
  have jump : follow srv.vm 114 m 1 = resume 116 139
      (srv.update 17 69 [(a.stage (i+1)).cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
