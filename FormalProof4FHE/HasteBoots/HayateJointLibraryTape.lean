module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryShape

@[expose] public section
/-! Execute the nested Code::transcript body. Its argument
projections, four frame labels, literal domain payload and return
slot are those of the library build. -/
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

open NativeTranscript (utf8)

def tape (s : Cursor) : Slot a := .data 0 fun j =>
  if j = 0 then Model.digest s.state else .empty

def byte : Slot a → Fin 256
  | .word n => Fin.ofNat _ n
  | _ => 0

def message (tag : ℕ) (x : Slot a) : Bytes :=
  match x with
  | .custom (.digest d) => List.ofFn d
  | _ => if tag = 128 then collect byte x else Wire.fields ((elements x).map sextic)

def absorb (api : Backend) (r : Slot a) (tag : ℕ) (x : Slot a) (s : Cursor) : Model.Write a :=
  match r.field 0 with
  | .custom (.digest d) =>
    let t := Cursor.feed api.hash {s with state := d} [⟨Fin.ofNat _ tag,message tag x⟩]
    some (.empty,tape t,t)
  | _ => none

def tapeService (api : Backend) : Service (Atom a) Cursor where
  global _ := .empty
  read _ _ _ := none
  modify id r args s := match id,args with
    | 179,[.word tag,x] | 169,[.word tag,x] => absorb api r tag x s
    | _,_ => none

def tapeVM (api : Backend) : Machine (Atom a) Cursor :=
  ⟨fun _ => .empty,JointVM.core (tapeService api)⟩

def beginTape (params claim : Slot a) (s : Cursor) : Progress (Atom a) Cursor :=
  .atBlock 0 ⟨fun i => if i = 1 then params else if i = 2 then claim else .empty,s⟩

def start (api : Backend) (params claim : Slot a) (s : Cursor) : Model.Read a :=
  match (tapeVM api).run Library.transcript (beginTape params claim s) 5 with
  | .returned v t => some (v,t)
  | _ => none

theorem start_eq :
    let b := load a role rest api c u
    let s := Vectors.start c api.hash rest role
    start api b.params b.claim (initial role rest api c) = some (tape s,s) := by
  intro b s
  let fr : List Frame := [⟨128,utf8 "hayate/prs/batchfold/v1"⟩,
    ⟨129,List.ofFn (api.hash c.key)⟩,fieldFrame 1 (elements (Model.fields (a := a) c.point).cell),
    fieldFrame 2 (elements (Model.fields (a := a) c.targets).cell)]
  let after := Cursor.feed api.hash (initial role rest api c) fr
  have ok : start api b.params b.claim (initial role rest api c) = some (tape after,after) := by
    rfl
  dsimp only [after,fr] at ok
  rw [Model.elements_fields,Model.elements_fields] at ok
  exact ok

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
