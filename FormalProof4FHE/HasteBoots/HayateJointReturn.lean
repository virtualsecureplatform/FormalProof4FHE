module
public import FormalProof4FHE.HasteBoots.HayateJointFinalCall

@[expose] public section
/-! The last loop checks each evaluation, then all six code
coordinates. A successful return contains the final tape digest.
The cleanup blocks preserve the full instrumented state. -/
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

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (i j : Nat) (t : Cell X) (q : Bundle X)

theorem point_expand (point : Slice X) (v : X) :
    reads srv ⟨242,(265,.present (.pair point.cell (.custom v)))::checking a i j t q,h⟩
      202 [point.cell] 252 (fun x => (278,x)::(270,.custom v)::checking a i j t q) :=
  reading 1 247 278 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem point_dot (rows v : X) :
    reads srv ⟨252,(278,.custom rows)::(270,.custom v)::checking a i j t q,h⟩
      171 [.custom rows,a.last.cell] 262
      (fun x => (273,x)::(270,.custom v)::checking a i j t q) :=
  reading 2 260 273 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem point_ne (value : Cell X) (v : X) :
    reads srv ⟨262,(273,value)::(270,.custom v)::checking a i j t q,h⟩
      34 [value,.custom v] 263 (fun x => (271,x)::checking a i j t q) :=
  reading 0 262 271 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem wrong_point :
    (program srv).rejects ⟨263,(271,.flag true)::checking a i j t q,h⟩ :=
  Code.absent 14 (out := h) (fun _ => rfl)

theorem point_loop :
    (program srv).leads ⟨263,(271,.flag false)::checking a i j t q,h⟩
      ⟨234,checking a i j t q,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem coordinates :
    reads srv ⟨241,finalData a i t q,h⟩ 205
      [.word 0,.word 6,a.last.cell,(a.stage i).cell,q.points.cell,.custom q.ids,q.values.cell]
      251 (fun x => (286,x)::finalData a i t q) :=
  reading 1 246 286 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem final_return (good : Bool) (answer : Cell X) (out : H) :
    (program srv).agrees ⟨251,(286,.flag good)::finalData a i t q,h⟩
      (.present answer) out (good = true ∧ t.field 0 = answer ∧ h = out) := by
  cases good
  · exact (Code.absent 14 (out := h) (fun _ => rfl) answer out).change (by simp)
  apply (Code.ends 14 (ans := .present (t.field 0)) (out := h) (fun _ => rfl)).change
  have inject {x y : Cell X} : Cell.present x = Cell.present y ↔ x = y := by
    constructor
    · intro eq
      exact congrArg (fun v => v.field 0) eq
    exact congrArg _
  simp only [inject,true_and]

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
