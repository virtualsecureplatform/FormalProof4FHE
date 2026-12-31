module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryCombined

@[expose] public section
/-! A typed execution of the parallel coordinate worker.
The iterator primitives retain the ordered id list, the point offset,
the vector of base coordinates and the encoded column word. -/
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

namespace Lane

variable {p : Plan K}


inductive Datum (p : Plan K) where
  | table (v : p.Message)
  | plan (enc : Encoder p)
  | input (x : Fin p.k → Goldilocks)
  | code (y : p.Col → Goldilocks)
  | indices (ids : List p.Col)
  | values (xs : List K)
  | zipped (xs : List (p.Col × K))

abbrev V (p : Plan K) := Cell (Datum p)

def atLane (x : K) (d : ℕ) : Goldilocks :=
  if lt : d < 6 then Model.coordinate x ⟨d,lt⟩ else 0

def compareAll (xs : List (p.Col × K)) (code : p.Col → Goldilocks) (d : ℕ) :=
  xs.all fun ix => decide (code ix.1 = atLane ix.2 d)

def calls : Calls (Datum p) Unit := fun id args m =>
  match id,args with
  | 24,[x] | 5,[x] | 399,[x] | 312,[x] | 565,[x] | 6,[x] => some (x,m)
  | 564,[.custom (.table x),f] =>
    match f.field 0 with
    | .word d => some (.custom (.input (fun l => atLane (x l) d)),m)
    | _ => none
  | 566,[.custom (.plan enc),.custom (.input x)] =>
    some (.custom (.code (fun i => HayateOrbit.projected enc.g enc.a i x)),m)
  | 330,[.vector n _] => some (.word n,m)
  | 409,[.custom (.values ys),start] =>
    match start.field 0 with
    | .word n => some (.custom (.values (ys.drop n)),m)
    | _ => none
  | 567,[.custom (.indices ids),.custom (.values xs)] => some (.custom (.zipped (ids.zip xs)),m)
  | 568,[.ptr i,f] =>
    match m.slots i,f.field 0,f.field 1 with
    | .custom (.zipped xs),.custom (.code word),.word d => some (.flag (compareAll xs word d),m)
    | _,_,_ => none
  | _,_ => none

def vm (p : Plan K) : Machine (Datum p) Unit := ⟨fun _ => .empty,calls⟩

def captured (enc : Encoder p) (table : p.Message) (offset : ℕ)
    (ids : p.Draws) (xs : List K) : V p :=
  .data 0 fun
  | 0 => .custom (.table table)
  | 1 => .pair (.custom (.plan enc)) .empty
  | 2 => .vector offset (fun _ => .empty)
  | 3 => .custom (.indices ((picks ids).sort (· ≤ ·)))
  | 4 => .custom (.values xs)
  | _ => .empty

def execute (cap : V p) (d : ℕ) : Bool :=
  let m := Locals.mk (fun i => if i = 1 then cap else if i = 2 then
    Cell.pair (.word d) .empty else .empty) ()
  match (vm p).run Library.checkCoordinate (.atBlock 0 m) 15 with
  | .returned (.flag ok) _ => ok
  | _ => false

theorem worker (enc : Encoder p) (table : p.Message) (offset : ℕ)
    (ids : p.Draws) (xs : List K) (d : Fin 6) :
    execute (captured enc table offset ids xs) d.val =
      Model.checkLane enc table ids (xs.drop offset) d := by
  let word := fun i => HayateOrbit.projected enc.g enc.a i (fun l => atLane (table l) d.val)
  change compareAll (((picks ids).sort (· ≤ ·)).zip (xs.drop offset)) word d.val = _
  simp only [compareAll,word,atLane,dite_eq_left d.isLt,Model.checkLane]

end Lane

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
