module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryColumn

@[expose] public section
/-! The nested combine_openings machine. The mutable iterator
yields addresses inside the accumulator vector. The two-argument
coefficient map uses the extracted closure, with bounds checks. -/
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

def values (o : Sparse) (w : ℕ) (coef : ℕ → Slot a) (len : ℕ) : Slot a :=
  if o.symbols.length = w*len then
    .present (vec len (score o w coef))
  else .absent

def accumulate (m : Locals (Atom a) Unit) (p i : ℕ) (v : Slot a) : Reply (Atom a) Unit :=
  match m.slots p with
  | .vector n f =>
      if i < n then
        match f i,v with
        | .custom (.scalar x),.custom (.scalar y) =>
          some (.empty,⟨Bank.store m.slots (.subptr p [i]) (Model.scalar (x+y)),()⟩)
        | _,_ => none
      else none
  | _ => none

def calls (a : Setup) : Calls (Atom a) Unit := fun id args m =>
  match id,args with
  | 140,[] => some (Model.scalar 0,m)
  | 80,[.custom (.index _ ids)] => some (.word (Wire.positions ids).length,m)
  | 293,[.custom (.scalar z),.word n] => some (vec n (fun _ => z),m)
  | 6,[.vector n f] | 387,[.vector n f] => some (.iter n f 0,m)
  | 388,[.iter n f 0,.vector k g] | 394,[.iter n f 0,.vector k g] =>
    some (.iter (min n k) (fun i => .pair (f i) (g i)) 0,m)
  | 389,[x] | 396,[x] | 5,[x] | 24,[x] | 136,[x] => some (x,m)
  | 390,[.ptr p] | 397,[.ptr p] => moveNext m p
  | 391,[.iter n f 0,closure] =>
    some (.iter n (fun i => get (closure.field 0) (f i)) 0,m)
  | 392,[.iter n f 0] => some (.vector n f,m)
  | 393,[.ptr p] =>
    match m.slots p with
    | .vector n _ => some (.iter n (fun i => .subptr p [i]) 0,m)
    | _ => none
  | 189,[.custom (.opening o),.custom (.index _ ids),.vector n f,.flag true] =>
    some (values o n f (Wire.positions ids).length,m)
  | 190,[x] => JointVM.branch m x
  | 395,[.data 0 _] => some (.absent,m)
  | 145,[.subptr p [i],v] => accumulate m p i v
  | _,_ => none

def code (a : Setup) : Code (Atom a) Unit :=
  ⟨Library.combine,⟨fun _ => .empty,calls a⟩⟩

def upto (x y : ℕ → K) (j i : ℕ) := if i < j then x i + y i else x i

theorem replace (x y : ℕ → K) (hi : i < n) :
    (vec (a := a) n (upto x y i)).replace [i] (Model.scalar (x i+y i)) =
      vec n (upto x y (i+1)) := by
  simp only [vec,Cell.replace,ite_eq_left hi]
  congr 1
  funext k
  by_cases eq : k = i
  · subst k; simp [slot,hi,upto]
  simp [slot,eq,upto,show k < i+1 ↔ k < i by omega]

theorem store (x y : ℕ → K) (p : ℕ) (m : Locals (Atom a) Unit)
    (hi : i < n) (eq : m.slots p = vec n (upto x y i)) :
    accumulate m p i (slot y n i) =
      some (.empty,m.write p (vec n (upto x y (i+1)))) := by
  have cur : slot (a := a) (upto x y i) n i = Model.scalar (x i) := by simp [slot,hi,upto]
  have add : slot (a := a) y n i = Model.scalar (y i) := by simp [slot,hi]
  have rep := replace (a := a) x y hi
  unfold accumulate
  rw [eq]
  simp only [vec,ite_eq_left hi,cur,add,Model.scalar,Bank.store,eq]
  exact congrArg (fun v => some (Cell.empty,Locals.write m p v)) rep

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
