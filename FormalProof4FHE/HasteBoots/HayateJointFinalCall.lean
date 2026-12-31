module
public import FormalProof4FHE.HasteBoots.HayateJointPolyCall
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameFinal

@[expose] public section
/-! At the last stage the release code consumes the residual,
checks its value against the final table, and starts the iterator over
out-of-domain points and their claimed values. -/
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

def finalData (a : Inputs X) (i : Nat) (t : Cell X) (q : Bundle X) : Live X :=
  [(88,t),(231,q.cell),(373,.flag false),(374,.flag false),(375,.flag false),
    (243,a.last.cell),(123,(a.stage i).cell)]

def checking (a : Inputs X) (i j : Nat) (t : Cell X) (q : Bundle X) : Live X :=
  (264,.iter q.count q.item j)::finalData a i t q

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (i j : Nat) (t : Cell X) (q : Bundle X)

theorem finish_point (w : Work X) (z : Cell X) :
    reads srv ⟨193,w.claims a i z .absent q.cell,h⟩ 192 [w.residual] 199
      (fun x => (251,x)::finalData a i w.tape q) :=
  reading 1 196 251 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem final_dot (weights : X) :
    reads srv ⟨199,(251,.custom weights)::finalData a i t q,h⟩ 171
      [.custom weights,a.last.cell] 209 (fun x => (246,x)::finalData a i t q) :=
  reading 2 206 246 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem final_ne (v : Cell X) :
    reads srv ⟨209,(246,v)::finalData a i t q,h⟩ 34 [v,q.value] 212
      (fun x => (244,x)::finalData a i t q) :=
  reading 0 209 244 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem false_claim :
    (program srv).rejects ⟨212,(244,.flag true)::finalData a i t q,h⟩ :=
  Code.absent 14 (out := h) (fun _ => rfl)

theorem points_start :
    (program srv).leads ⟨212,(244,.flag false)::finalData a i t q,h⟩
      ⟨234,checking a i 0 t q,h⟩ :=
  Code.path 7 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem take_point (lt : j < q.count) :
    (program srv).leads ⟨234,checking a i j t q,h⟩
      ⟨242,(265,.present (q.item j))::checking a i (j+1) t q,h⟩ := by
  let s : Site X H := ⟨234,checking a i j t q,h⟩
  let m := fun b => (program srv).before s b 0 234
  have call (b : Bank X) : (program srv).run s b 1 = resume 237 265
      (if j < q.count then some (.present (q.item j),
        (m b).write 264 (.iter q.count q.item (j+1))) else some (.absent,m b)) := rfl
  simp only [ite_eq_left lt] at call
  let u : Site X H := ⟨237,(265,.present (q.item j))::checking a i (j+1) t q,h⟩
  have step : (program srv).leads s u :=
    Code.hop 1 (m := fun b => ((m b).write 264 (.iter q.count q.item (j+1))).write 265
      (.present (q.item j))) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem end_points :
    (program srv).leads ⟨234,checking a i q.count t q,h⟩ ⟨241,finalData a i t q,h⟩ := by
  let s : Site X H := ⟨234,checking a i q.count t q,h⟩
  let m := fun b => (program srv).before s b 0 234
  have call (b : Bank X) : (program srv).run s b 1 = resume 237 265
      (if q.count < q.count then some (.present (q.item q.count),
        (m b).write 264 (.iter q.count q.item (q.count+1))) else some (.absent,m b)) := rfl
  simp only [ite_eq_right (Nat.lt_irrefl _)] at call
  let u : Site X H := ⟨237,(265,.absent)::finalData a i t q,h⟩
  have step : (program srv).leads s u :=
    Code.hop 1 (m := fun b => (m b).write 265 .absent) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
