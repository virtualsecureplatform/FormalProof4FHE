module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameAuth

@[expose] public section
/-! The claims layout, transcript frame and mutable residual at each
nonterminal stage. The new sum replaces the old value before the
child polynomial iterator starts. -/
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

structure Bundle (X : Type) where
  value : Cell X
  points : Slice X
  ids : X
  values : Slice X

def Bundle.cell (q : Bundle X) : Cell X := .data 0 fun
  | 0 => q.value
  | 1 => q.points.cell
  | 2 => .custom q.ids
  | 3 => q.values.cell
  | _ => .empty

structure Pending (X : Type) where
  tape : Cell X
  points : Cell X
  value : Cell X
  residual : Cell X

def Pending.live (w : Pending X) (a : Args X) (i : Nat) : Live X :=
  [(69,w.tape),(128,w.points),(95,w.value),(101,w.residual),
    (119,.word i),(249,(a.stage (i+1)).cell),(114,.iter a.limit a.item (i+1))]

def Pending.move (w : Pending X) (tape : Cell X) := { w with tape }

def Carry.pending (s : Carry X) (points : Cell X) : Pending X :=
  ⟨s.tape,points,s.value,s.residual⟩

def Pending.batch (w : Pending X) (a : Args X) (i : Nat) (q : Bundle X) : Live X :=
  (185,q.cell)::(120,(a.stage i).cell)::w.live a i

variable {points : Cell X} {q : Bundle X} {w : Pending X}

theorem claim_fields (ok : Active srv a 157
    ((185,q.cell)::s.bound a i (.present (a.stage (i+1)).cell) points) h t) :
    ∃ x y u, srv.modify 21 s.tape [.word 9,q.values.cell] h = some (x,y,u) ∧
      Active srv a 165 (((s.move y).pending points).batch a i q) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((185,q.cell)::s.bound a i (.present (a.stage (i+1)).cell) points) h
  let p := site srv 157 m 2 162
  have jump : follow srv.vm 157 m 3 = resume 165 251
      (srv.update 21 69 [.word 9,q.values.cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem claim_batch (ok : Active srv a 165 (w.batch a i q) h t) :
    ∃ x y u, srv.modify 38 w.tape [q.cell] h = some (x,y,u) ∧
      Active srv a 168 ((259,x)::(w.move y).batch a i q) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b (w.batch a i q) h
  let p := before srv.vm 165 m
  have jump : follow srv.vm 165 m 1 = resume 168 259 (srv.update 38 69 [q.cell] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem claim_add {sum : Cell X} {coeff : X}
    (ok : Active srv a 168 ((259,.pair sum (.custom coeff))::w.batch a i q) h t) :
    ∃ x y u, srv.modify 39 w.residual [q.cell,(a.stage i).cell.field 0,.custom coeff] h =
        some (x,y,u) ∧
      Active srv a 175 ({w with residual := y, value := sum}.live a i) u t := by
  obtain ⟨b,run⟩ := ok
  let m := frame a b ((259,.pair sum (.custom coeff))::w.batch a i q) h
  let p := site srv 168 m 1 172
  have jump : follow srv.vm 168 m 2 = resume 175 264
      (srv.update 39 101 [q.cell,(a.stage i).cell.field 0,.custom coeff] p) := by rfl
  obtain ⟨x,y,u,eq,more⟩ := write_out run jump
  exact ⟨x,y,u,eq,retain more ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
