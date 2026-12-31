module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryInner

@[expose] public section
/-! Both halves of the column iterator have the deduplicated
sample length. The post-loop discriminant reads the successful
Option branch, then cleanup returns to the next group. -/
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

variable (o : Outer a) (n i : ℕ) (x y : ℕ → K)


def combineAt (o : Outer a) (n : ℕ) (x y : ℕ → K) : Site (Atom a) Unit :=
  ⟨27,(37,.present (vec n y))::(31,.iter n (fun j => .subptr 5 [j]) 0)::
    (5,vec n x)::o.locals,()⟩

theorem start_zip : (code a).leads (combineAt o n x y) (loop o n 0 x y) := by
  let view : Site (Atom a) Unit := ⟨36,(48,.iter (min n n) (pair a n y) 0)::
    (5,vec n x)::(36,continued n y)::o.locals,()⟩
  have eq : view = loop o n 0 x y := by
    have nil : upto x y 0 = x := by funext j; simp [upto]
    dsimp only [view,loop,each]
    rw [min_self,nil]
  rw [← eq]
  exact Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem full :
    vec (a := a) n (upto x y n) = vec n (fun j => x j + y j) := by
  unfold vec
  congr 1
  funext j
  by_cases lt : j < n <;> simp [slot,lt,upto]

theorem cleanup :
    (code a).leads (loop o n n x y) (outside o n (fun p => x p+y p)) := by
  let m := fun b => (code a).before (loop o n n x y) b 0 36
  have call (b : Bank (Atom a)) := iterate o n n x y b
  simp only [ite_eq_right (Nat.lt_irrefl _)] at call
  let endAt : Site (Atom a) Unit :=
    ⟨39,(49,.absent)::(5,vec n (upto x y n))::(36,continued n y)::o.locals,()⟩
  have done : (code a).leads (loop o n n x y) endAt :=
    Code.hop 1 (m := fun b => (m b).write 49 .absent) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  dsimp only [endAt] at done
  rw [full] at done
  exact done.trans (Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩))

theorem added :
    (code a).leads (combineAt o n x y) (outside o n (fun p => x p+y p)) :=
  (start_zip o n x y).trans ((cells o n n x y le_rfl).trans (cleanup o n x y))

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
