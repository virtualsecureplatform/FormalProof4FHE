module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryRows
public import FormalProof4FHE.HasteBoots.HayateJointLibraryOrder

@[expose] public section
/-! Initialize combine_openings and select its next group.
The outer iterator pairs each opening with the matching group even
when the physical permutation interleaves separate tables. -/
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

def entry (openings gs ids mix : Slot a) : Site (Atom a) Unit :=
  ⟨0,[(1,openings),(2,gs),(3,ids),(4,mix)],()⟩

variable (c : Vectors.Claim w) (u : Vectors.Authentication) (ids : (P a j).Draws)
    (mix : Scales (w.val+1) K)


def pairAt (i : ℕ) : Slot a :=
  .pair ((base u).get i) ((groups c.layout).get i)

def outer (i : ℕ) : Outer a :=
  ⟨.index j ids,vec (w.val+1) (widen mix),.iter c.layout.groups (pairAt c u) i⟩

def start : Site (Atom a) Unit :=
  entry (base u).cell (groups c.layout).cell (.custom (.index j ids)) (vec (w.val+1) (widen mix))

def stageAt (i : ℕ) :=
  outside (outer (j := j) c u ids mix i) (Wire.positions ids).length (total c u mix i)

theorem begin_outer (eq : u.base.val.length = c.layout.groups) :
    (code a).leads (start (j := j) c u ids mix) (stageAt (j := j) c u ids mix 0) := by
  let o : Outer a := ⟨.index j ids,vec (w.val+1) (widen mix),
    .iter (min u.base.val.length c.layout.groups) (pairAt c u) 0⟩
  let next := outside o (Wire.positions ids).length (fun _ => 0)
  have step : (code a).leads (start (j := j) c u ids mix) next :=
    Code.path 7 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  dsimp only [next,o] at step
  rw [eq,min_self] at step
  rw [stageAt,empty]
  exact step

theorem next (i : ℕ) :
    let s := stageAt (j := j) c u ids mix i
    let m := fun b => (code a).before s b 0 13
    ∀ b, (code a).run s b 1 = resume 14 15 (if i < c.layout.groups then
        some (.present (pairAt c u i),
          (m b).write 14 (.iter c.layout.groups (pairAt c u) (i+1)))
      else some (.absent,m b)) := fun _ => rfl

def selectedPair (g : Fin c.layout.groups) : Live (Atom a) :=
  (15,.present (.pair (.custom (.opening (Vectors.base c u g))) (group c.layout g)))::
    (5,vec (Wire.positions ids).length (total c u mix g.val))::
      (outer (j := j) c u ids mix (g.val+1)).locals

theorem pick (g : Fin c.layout.groups) :
    (code a).leads (stageAt (j := j) c u ids mix g)
      ⟨16,selectedPair (j := j) c u ids mix g,()⟩ := by
  let s := stageAt (j := j) c u ids mix g
  let m := fun b => (code a).before s b 0 13
  have order : pairAt (a := a) c u g = .pair (.custom (.opening (Vectors.base c u g)))
      (group c.layout g) := by
    rw [pairAt,groups]
    dsimp only
    rw [dite_eq_left g.isLt]
    rfl
  have call (b : Bank (Atom a)) := next (j := j) c u ids mix g b
  simp only [ite_eq_left g.isLt] at call
  let t : Site (Atom a) Unit :=
    ⟨14,(15,.present (pairAt c u g))::(5,vec (Wire.positions ids).length
      (total c u mix g.val))::(outer (j := j) c u ids mix (g.val+1)).locals,()⟩
  have step : (code a).leads s t :=
    Code.hop 1 (m := fun b => ((m b).write 14 (.iter c.layout.groups (pairAt c u) (g.val+1))).write
      15 (.present (pairAt c u g))) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  dsimp only [t] at step
  rw [order] at step
  exact step.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
