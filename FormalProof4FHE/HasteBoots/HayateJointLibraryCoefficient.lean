module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryGroups

@[expose] public section
/-! Execute the coefficient lookup closure, including its
explicit bounds check. A group may request a noncontiguous subset
of the physical rows. -/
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

def slot (x : ℕ → K) (n i : ℕ) : Slot a :=
  if i < n then Model.scalar (x i) else .empty

def vec (n : ℕ) (x : ℕ → K) : Slot a := .vector n (slot x n)

def widen (mix : Fin n → K) (i : ℕ) : K := if h : i < n then mix ⟨i,h⟩ else 0

def coeffVM (a : Setup) : Machine (Atom a) Unit :=
  ⟨fun _ => .empty,fun _ _ _ => none⟩

def coeffArgs (mix row : Slot a) : Locals (Atom a) Unit :=
  ⟨fun i => if i = 1 then .pair mix .empty else if i = 2 then .pair row .empty else .empty,()⟩

def get (mix row : Slot a) : Slot a :=
  match (coeffVM a).run Library.coefficient (.atBlock 0 (coeffArgs mix row)) 2 with
  | .returned v _ => v
  | _ => .empty

theorem get_eq (mix : Fin n → K) (r : Fin n) :
    get (a := a) (vec n (widen mix)) (.word r.val) = Model.scalar (mix r) := by
  let vm := coeffVM a
  let m : Locals (Atom a) Unit := coeffArgs (vec n (widen mix)) (.word r.val)
  let code : Code (Atom a) Unit := ⟨Library.coefficient,vm⟩
  let b := code.before ⟨0,[],()⟩ m.slots 0 0
  have first : vm.run Library.coefficient (.atBlock 0 m) 1 =
      (if decide (r.val < n) = true then Progress.atBlock 2 b else .stopped) := rfl
  rw [decide_eq_true r.isLt,ite_eq_left rfl] at first
  have last : vm.run Library.coefficient (.atBlock 0 m) 2 =
      .returned (if r.val < n then slot (widen mix) n r.val else .empty) () := by
    rw [Machine.run,first]
    rfl
  rw [ite_eq_left r.isLt,slot,ite_eq_left r.isLt,widen,dite_eq_left r.isLt] at last
  unfold get
  change (match vm.run Library.coefficient (.atBlock 0 m) 2 with
    | .returned v _ => v | _ => .empty) = _
  rw [last]

theorem selected (l : Layout n) (g : Fin l.groups) (mix : Fin n → K) (p : Fin (l.width g)) :
    get (a := a) (vec n (widen mix))
      (if h : p.val < l.width g then .word (l.index ⟨g,⟨p.val,h⟩⟩).val else .empty) =
    Model.scalar (mix (l.index ⟨g,p⟩)) := by
  rw [dite_eq_left p.isLt]
  exact get_eq _ _

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
