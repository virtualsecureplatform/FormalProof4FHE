module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryCombined

@[expose] public section
/-! A single dispatcher for the extracted joint verifier. It
runs the library transcript, group worker and accumulator bodies.
Shared field, sparse, folding and challenge operations use the
existing projected verifier model. -/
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

def cap (x s z ids vals : Slot a) : Slot a := .data 0 fun
  | 0 => x
  | 1 => s
  | 2 => z
  | 3 => ids
  | 4 => vals
  | _ => .empty

def startPoint (top : Fin 6) (x : Slot a) : Slot a :=
  .custom (.residual top (Verifier.atPoint a top (Rust.takeN (P a top).m 0 (elements x))))

def matrix (xs : List K) (t n : ℕ) (i : Fin t) (k : Fin n) :=
  Rust.takeN (t*n) 0 xs (finProdFinEquiv (i,k))

def claimHead (a : Setup) (j : Fin 6) (v z ans : Slot a) (mix : Fin n → K)
    (ids : (P a j).Draws) (obs : Slot a) : Slot a :=
  let xs := elements ans
  let vals := List.ofFn (fun i => dot mix (matrix xs (xs.length/n) n i)) ++ elements obs
  .data 0 fun
    | 0 => v
    | 1 => z
    | 2 => .custom (.index j ids)
    | 3 => (vector vals).cell
    | _ => .empty

def read (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a)) (s : Cursor) :
    Model.Read a :=
  match id,xs with
  | 34,_ => Model.read api top 40 xs s
  | 167,[params,claim] => start api params claim s
  | 171,_ => Model.read api top 25 xs s
  | 172,[x] => some (startPoint top x,s)
  | 178,_ => Model.read api top 29 xs s
  | 185,[pairs,layer,ids] => record s (parallel api pairs layer ids)
  | 186,_ => Model.read api top 34 xs s
  | 188,[ops,gs,ids,.custom (.weights n mix)] =>
      (Accumulate.execute ops gs ids (Accumulate.vec n (Accumulate.widen mix))).map (·,s)
  | 189,_ => Model.read api top 35 xs s
  | 191,[v,z,ans,.custom (.weights _ mix),.custom (.index j ids),obs] =>
      some (claimHead a j v z ans mix ids obs,s)
  | 191,_ => Model.read api top 36 xs s
  | 192,_ => Model.read api top 37 xs s
  | 202,_ => Model.read api top 24 xs s
  | 204,_ => Model.read api top 52 xs s
  | 205,[.word 0,.word n,x,stage,z,ids,v] =>
      (Model.lanes n (cap x stage z ids v)).map fun b => (.flag b,s)
  | _,_ => none

def draw (cfg : Model.Config a) (s : Cursor) : ℕ → Model.Write a
  | 0 => none
  | n+1 =>
    if small : n < 1024 then
      Model.offer cfg s (request 7 (n+1)) ((standard a).draw ⟨n,small⟩).read
        (fun mix => .custom (.weights (n+1) mix))
    else none

def wrap (rx : Slot a) (s : Cursor) (act : Model.Write a) : Model.Write a :=
  match rx.field 0 with
  | .custom (.digest d) =>
    if d = s.state then act.map fun p => (p.1,tape p.2.2,p.2.2) else none
  | _ => none

def write (cfg : Model.Config a) (id : ℕ) (r : Slot a) (xs : List (Slot a))
    (s : Cursor) : Model.Write a :=
  match id,xs with
  | 168,_ => wrap r s (Model.write cfg 17 Model.tape xs s)
  | 169,_ => wrap r s (Model.write cfg 21 Model.tape xs s)
  | 170,[.word 7,.word n] => wrap r s (draw cfg s n)
  | 170,[.word 11,.word 1] => wrap r s (Model.scalarDraw cfg s)
  | 179,_ => wrap r s (Model.write cfg 30 Model.tape xs s)
  | 182,_ => wrap r s (Model.write cfg 32 Model.tape xs s)
  | 193,_ => wrap r s (Model.write cfg 38 Model.tape xs s)
  | 194,_ => Model.write cfg 39 r xs s
  | 200,_ => Model.write cfg 48 r xs s
  | _,_ => none

def service (cfg : Model.Config a) : Service (Atom a) Cursor :=
  ⟨fun i => if i = 15 then .word 6 else .empty,read cfg.api cfg.top,write cfg⟩

abbrev machine (cfg : Model.Config a) := JointVM.program (service cfg)

def runs (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail) (role : Bool)
    (c : Vectors.Claim w) (u : Vectors.Authentication) (value : Digest) (t : Cursor) :=
  let b := load a role rest api c u
  (machine (Model.config a api f role)).attempts
    (b.entry (initial role rest api c)) (fun _ => .empty) (.present (Model.digest value)) t

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
