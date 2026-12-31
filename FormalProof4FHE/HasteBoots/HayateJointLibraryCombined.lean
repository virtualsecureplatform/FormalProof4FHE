module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryAccumulate
public import FormalProof4FHE.HasteBoots.HayateJointNormal

@[expose] public section
/-! Normal return of the extracted combine_openings body,
including the contents of the Some payload. Authentication alone
supplies the symbol length for every group. -/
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

def decodeReturn (x : Slot a) : Slot a :=
  match x with
  | .data 1 f => .present (f 0)
  | .data 0 _ => .absent
  | _ => .empty

def execute (openings gs ids mix : Slot a) : Option (Slot a) :=
  ((code a).normal (entry openings gs ids mix)).map (fun p => decodeReturn p.1)

variable (c : Vectors.Claim w) (u : Vectors.Authentication) (ids : (P a j).Draws)
    (mix : Scales (w.val+1) K)


theorem exit :
    let n := c.layout.groups
    let s := stageAt (j := j) c u ids mix n
    let result := vec (a := a) (Wire.positions ids).length (total c u mix n)
    ∃ r : Slot a, (code a).agrees s r () True ∧ decodeReturn r = .present result := by
  intro n s result
  let m := fun b => (code a).before s b 0 13
  have call (b : Bank (Atom a)) := next (j := j) c u ids mix n b
  simp only [ite_eq_right (show ¬n < c.layout.groups from Nat.lt_irrefl n)] at call
  let t : Site (Atom a) Unit := ⟨14,[(15,.absent),(5,result)],()⟩
  have step : (code a).leads s t :=
    Code.hop 1 (m := fun b => (m b).write 15 .absent) call (fun _ => ⟨rfl,rfl,rfl,trivial⟩)
  let r := Cell.present result
  have ret (b : Bank (Atom a)) : (code a).run t b 2 = .returned r () := by
    let f := (((code a).before t b 1 15).slots 0).field
    have defn : (code a).run t b 2 = .returned (.data 1 f) () := rfl
    rw [defn]
    apply congrArg (fun fn => Progress.returned (Cell.data 1 fn) ())
    funext i
    cases i <;> rfl
  refine ⟨r,step.agree ?_,rfl⟩
  apply (Code.ends 2 (ans := r) (out := ()) ret).change
  simp

theorem run (eq : u.base.val.length = c.layout.groups)
    (valid : Vectors.valid (i := j) c u ids) :
    execute (base u).cell (groups c.layout).cell (.custom (.index j ids)) (vec (w.val+1) (widen mix)) =
      some (.present (Model.vector (a := a) (Model.requested (p := P a j) ids
        (Vectors.combined (i := j) c u ids mix))).cell) := by
  obtain ⟨r,done,read⟩ := exit (j := j) c u ids mix
  have path := (begin_outer (j := j) c u ids mix eq).trans
    (through (j := j) c u ids mix valid c.layout.groups le_rfl)
  have result := Code.reached (path.agree done)
  unfold start at result
  rw [execute,result,Option.map_some]
  dsimp only
  rw [read,ordered]

theorem authenticated (eq : u.base.val.length = c.layout.groups) {ks : List Bytes}
    (ok : c.layout.authenticate (i := j) api (Vectors.base c u) ids = some ks) :
    execute (base u).cell (groups c.layout).cell (.custom (.index j ids)) (vec (w.val+1) (widen mix)) =
      some (.present (Model.vector (a := a) (Model.requested (p := P a j) ids
        (Vectors.combined (i := j) c u ids mix))).cell) :=
  run (j := j) c u ids mix eq (Vectors.sized ok)

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
