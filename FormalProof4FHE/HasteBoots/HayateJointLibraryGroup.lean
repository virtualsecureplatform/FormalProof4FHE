module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryTape

@[expose] public section
/-! The library's extracted Rayon closure reads each physical
root and row count and calls the sparse verifier with the head
stage's log degree and the shared draw vector. -/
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

abbrev Trace := Option (List Bytes)

def groupCalls (api : Backend) : Calls (Atom a) Trace := fun id args m =>
  match id,args with
  | 155,[.word n] => if n = 0 then none else some (.word n.log2,m)
  | 5,[x] => some (x,m)
  | 90,[.vector n _] => some (.word n,m)
  | 386,[.custom (.opening o),.custom (.digest d),.word k,.custom (.index _ ids),.word n] =>
    let trace := api.authenticate n d k (Wire.positions ids) o.symbols o.siblings
    some (.flag trace.isSome,⟨m.slots,trace⟩)
  | _,_ => none

def groupVM (api : Backend) : Machine (Atom a) Trace := ⟨fun _ => .empty,groupCalls api⟩

def groupArgs (layer ids x : Slot a) : Locals (Atom a) Trace :=
  ⟨fun i => if i = 1 then .pair layer ids else if i = 2 then .pair x .empty else .empty,none⟩

def trace (api : Backend) (layer ids x : Slot a) : Trace :=
  match (groupVM api).run Library.authenticateGroup
      (.atBlock 0 (groupArgs layer ids x)) 5 with
  | .returned (.flag true) keys => keys
  | _ => none

theorem positive (j : Fin 6) : (stage j).N ≠ 0 := by revert j; decide +kernel

theorem trace_eq (l : Layout n) (g : Fin l.groups) (o : Sparse) (ids : (P a j).Draws) :
    trace api (stageAt a j).cell (.custom (.index j ids))
      (.pair (group l g) (.custom (.opening o))) =
    api.authenticate (l.width g) (l.root g) (stage j).N.log2
      (Wire.positions ids) o.symbols o.siblings := by
  let srv : Machine (Atom a) Trace := groupVM api
  let m := groupArgs (stageAt a j).cell (.custom (.index j ids))
    (.pair (group l g) (.custom (.opening o)))
  let obj := Progress.atBlock 0 m
  let code : Code (Atom a) Trace := ⟨Library.authenticateGroup,srv⟩
  let b := code.before ⟨0,[],none⟩ m.slots 0 0
  have first : srv.run Library.authenticateGroup obj 1 = resume 2 10
      (if (stage j).N = 0 then none else some (.word (stage j).N.log2,b)) := rfl
  rw [ite_eq_right (positive j)] at first
  let ks := api.authenticate (l.width g) (l.root g) (stage j).N.log2
    (Wire.positions ids) o.symbols o.siblings
  have done : srv.run Library.authenticateGroup obj 5 = .returned (.flag ks.isSome) ks := by
    rw [show 5 = 1+4 by rfl,Machine.run_add,first]
    rfl
  unfold trace
  change (match srv.run Library.authenticateGroup obj 5 with
    | .returned (.flag true) keys => keys
    | _ => none) = ks
  rw [done]
  cases ks <;> rfl

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
