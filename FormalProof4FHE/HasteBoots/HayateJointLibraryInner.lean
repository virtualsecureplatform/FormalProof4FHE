module
public import FormalProof4FHE.HasteBoots.HayateJointLibrarySum

@[expose] public section
/-! Run the mutable zip over one group's column evaluations.
Each pointer comes from the bounds-checked iterator and updates one
slot without changing the outer iterator or its borrows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

namespace Accumulate
open WhirMultiProof (baseValue)
open Model (elem)
variable {m : ℕ}

structure Outer (a : Setup) where
  ids : Atom a
  mix : Slot a
  iterator : Slot a

def Outer.locals (o : Outer a) : Live (Atom a) :=
  [(3,.custom o.ids),(4,o.mix),(14,o.iterator)]

def pair (a : Setup) (n : ℕ) (y : ℕ → K) (i : ℕ) : Slot a :=
  .pair (.subptr 5 [i]) (slot y n i)

def continued (n : ℕ) (y : ℕ → K) : Slot a :=
  .data 0 fun j => if j = 0 then vec n y else .empty

def each (o : Outer a) (n i : ℕ) (x y : ℕ → K) : Live (Atom a) :=
  (48,.iter n (pair a n y) i)::(5,vec n (upto x y i))::(36,continued n y)::o.locals

def loop (o : Outer a) (n i : ℕ) (x y : ℕ → K) : Site (Atom a) Unit :=
  ⟨36,each o n i x y,()⟩

def outside (o : Outer a) (n : ℕ) (x : ℕ → K) : Site (Atom a) Unit :=
  ⟨13,(5,vec n x)::o.locals,()⟩

variable (o : Outer a) (n i : ℕ) (x y : ℕ → K)


def active (o : Outer a) (n i : ℕ) (x y : ℕ → K) : Live (Atom a) :=
  [(49,.present (pair a n y i)),(48,.iter n (pair a n y) (i+1)),(5,vec n (upto x y i)),(36,continued n y)] ++
    o.locals

theorem iterate :
    let s := loop o n i x y
    let m := fun b => (code a).before s b 0 36
    ∀ b, (code a).run s b 1 = resume 39 49 (if i < n then
        some (.present (pair a n y i),(m b).write 48 (.iter n (pair a n y) (i+1)))
      else some (.absent,m b)) := fun _ => rfl

theorem at_cell (lt : i < n) :
    (code a).leads (loop o n i x y) ⟨43,active o n i x y,()⟩ := by
  let m := fun b => (code a).before (loop o n i x y) b 0 36
  have call (b : Bank (Atom a)) := iterate o n i x y b
  simp only [ite_eq_left lt] at call
  let s : Site (Atom a) Unit := ⟨39,active o n i x y,()⟩
  have step : (code a).leads (loop o n i x y) s :=
    Code.hop 1 (m := fun b => ((m b).write 48 (.iter n (pair a n y) (i+1))).write 49
      (.present (pair a n y i))) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem write_cell (lt : i < n) :
    (code a).leads ⟨43,active o n i x y,()⟩ (loop o n (i+1) x y) := by
  let s : Site (Atom a) Unit := ⟨43,active o n i x y,()⟩
  let m := fun b => (code a).before s b 0 43
  let done : Site (Atom a) Unit := ⟨45,each o n (i+1) x y,()⟩
  have call (b : Bank (Atom a)) : (code a).run s b 1 =
      .atBlock 45 (((m b).write 5 (vec n (upto x y (i+1)))).write 55 .empty) :=
    Code.call 0 43 (id := 145) (args := [.subptr 5 [i],slot y n i]) rfl rfl
      (store x y 5 (m b) lt rfl)
  have step : (code a).leads s done :=
    Code.hop 1 (m := fun b => ((m b).write 5 (vec n (upto x y (i+1)))).write 55 .empty)
      call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem cells (le : i ≤ n) : (code a).leads (loop o n 0 x y) (loop o n i x y) := by
  induction i with
  | zero => exact Code.path 0 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  | succ i ih =>
    exact (ih (by omega)).trans
      ((at_cell o n i x y le).trans (write_cell o n i x y le))

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
