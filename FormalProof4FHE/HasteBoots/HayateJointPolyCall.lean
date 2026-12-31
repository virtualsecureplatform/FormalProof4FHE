module
public import FormalProof4FHE.HasteBoots.HayateJointBatchCall
public import FormalProof4FHE.HasteBoots.HayateSwitchFramePoly

@[expose] public section
/-! Execute one polynomial iteration and the fold that uses
the accumulated challenges. The challenge vector is extended only
after next consumes the previous value and the current polynomial. -/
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
variable (p : Pending X) (i j : Nat) (g : Slice X)

theorem fetch_poly (lt : j < (polys a i).len) (xs : Nat → Cell X)
    (eq : (polys a i).get j = .vector 2 xs) :
    (program srv).leads ⟨224,each p a i j g,h⟩
      ⟨230,(329,.present (.vector 2 xs))::each p a i (j+1) g,h⟩ := by
  let s : Site X H := ⟨224,each p a i j g,h⟩
  let m := fun b => (program srv).before s b 0 224
  have call (b : Bank X) : (program srv).run s b 1 = resume 227 329
      (if j < (polys a i).len then some (.present ((polys a i).get j),
        (m b).write 328 (iter (polys a i) (j+1))) else some (.absent,m b)) := rfl
  simp only [ite_eq_left lt,eq] at call
  let t : Site X H := ⟨227,(329,.present (.vector 2 xs))::each p a i (j+1) g,h⟩
  have step : (program srv).leads s t :=
    Code.hop 1 (m := fun b => ((m b).write 328 (iter (polys a i) (j+1))).write 329
      (.present (.vector 2 xs))) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem end_polys (eq : j = (polys a i).len) :
    (program srv).leads ⟨224,each p a i j g,h⟩ ⟨229,foldState p a i g,h⟩ := by
  let s : Site X H := ⟨224,each p a i j g,h⟩
  let m := fun b => (program srv).before s b 0 224
  have call (b : Bank X) : (program srv).run s b 1 = resume 227 329
      (if j < (polys a i).len then some (.present ((polys a i).get j),
        (m b).write 328 (iter (polys a i) (j+1))) else some (.absent,m b)) := rfl
  simp only [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq eq.symm))] at call
  let t : Site X H := ⟨227,(329,.absent)::foldState p a i g,h⟩
  have step : (program srv).leads s t :=
    Code.hop 1 (m := fun b => (m b).write 329 .absent) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

variable (xs sample : Nat → Cell X) (z : X)

theorem poly_fields :
    writes srv ⟨230,(329,.present (.vector 2 xs))::each p a i j g,h⟩ 169 p.tape
      [.word 10,.vector 2 xs] 233 (fun _ y => (333,.vector 2 xs)::each (p.move y) a i j g) :=
  writing 0 230 334 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem poly_draw :
    writes srv ⟨233,(333,.vector 2 xs)::each p a i j g,h⟩ 170 p.tape
      [.word 11,.word 1] 236 (fun x y => (342,x)::(333,.vector 2 xs)::each (p.move y) a i j g) :=
  writing 0 233 342 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem poly_get (eq : sample 0 = .custom z) :
    (program srv).leads ⟨236,(342,.vector 1 sample)::(333,.vector 2 xs)::each p a i j g,h⟩
      ⟨240,(340,.custom z)::(333,.vector 2 xs)::each p a i j g,h⟩ := by
  rw [← eq]
  exact Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem poly_next :
    reads srv ⟨240,(340,.custom z)::(333,.vector 2 xs)::each p a i j g,h⟩
      204 [p.value,.vector 2 xs,.custom z] 250
      (fun v => (344,v)::(339,.custom z)::each p a i j g) :=
  reading 1 245 344 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem poly_push (v : Cell X) :
    (program srv).leads ⟨250,(344,v)::(339,.custom z)::each p a i j g,h⟩
      ⟨224,each { p with value := v } a i j (g.snoc (.custom z)),h⟩ :=
  Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem fold :
    writes srv ⟨229,foldState p a i g,h⟩ 200 p.residual [.word (a.stage (i+1)).width,g.cell]
      235 (fun _ r => foldState { p with residual := r } a i g) :=
  writing 1 232 351 109 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem expand :
    reads srv ⟨235,foldState p a i g,h⟩ 202 [g.cell] 243
      (fun rows => (358,rows)::live p a i) :=
  reading 1 238 358 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem go (rows : X) :
    (program srv).leads ⟨243,(358,.custom rows)::live p a i,h⟩
      (Work.loop ⟨p.tape,p.points,rows,p.value,p.residual⟩ a (i+1) h) :=
  Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
