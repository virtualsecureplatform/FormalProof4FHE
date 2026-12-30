module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackFrame

@[expose] public section
/-! The transcript, batch and residual updates reach the start of
the child polynomial loop. -/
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
variable {points : Cell X} {q : Bundle X} {w : Pending X}

theorem claim_fields {x y : Cell X} {u : H}
    (op : srv.modify 21 s.tape [.word 9,q.values.cell] h = some (x,y,u))
    (tail : Ensures srv a 165 (((s.move y).pending points).batch a i q) u t) :
    Ensures srv a 157 ((185,q.cell)::s.bound a i (.present (a.stage (i+1)).cell) points) h t := by
  intro b
  let m := frame a b (protect 157 ((185,q.cell)::s.bound a i (.present (a.stage (i+1)).cell) points)) h
  let p := site srv 157 m 2 162
  have jump : follow srv.vm 157 m 3 = resume 165 251
      (srv.update 21 69 [.word 9,q.values.cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem claim_batch {x y : Cell X} {u : H}
    (op : srv.modify 38 w.tape [q.cell] h = some (x,y,u))
    (tail : Ensures srv a 168 ((259,x)::(w.move y).batch a i q) u t) :
    Ensures srv a 165 (w.batch a i q) h t := by
  intro b
  let m := frame a b (w.batch a i q) h
  let p := before srv.vm 165 m
  have jump : follow srv.vm 165 m 1 = resume 168 259 (srv.update 38 69 [q.cell] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem claim_add {sum : Cell X} {coeff : X} {x y : Cell X} {u : H}
    (op : srv.modify 39 w.residual [q.cell,(a.stage i).cell.field 0,.custom coeff] h = some (x,y,u))
    (tail : Ensures srv a 175 ({w with residual := y, value := sum}.live a i) u t) :
    Ensures srv a 168 ((259,.pair sum (.custom coeff))::w.batch a i q) h t := by
  intro b
  let m := frame a b ((259,.pair sum (.custom coeff))::w.batch a i q) h
  let p := site srv 168 m 1 172
  have jump : follow srv.vm 168 m 2 = resume 175 264
      (srv.update 39 101 [q.cell,(a.stage i).cell.field 0,.custom coeff] p) := by rfl
  refine (write_step srv jump op).mpr ?_
  exact resume_of tail ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Back

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
