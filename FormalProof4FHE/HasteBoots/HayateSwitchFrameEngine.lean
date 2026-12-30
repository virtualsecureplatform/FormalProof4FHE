module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameUpdate
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameColumns

@[expose] public section
/-! Interpret the remaining verifier calls. The dispatcher is fixed
before the proof vector is supplied. Its input parameters are the
public setup, role, hash and response stream. Calls with missing
responses have no normal return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


variable (c : Config a)

def bind (h : Cursor) (fr : Frame) : Write a :=
  some (.empty,tape,h.feed c.api.hash [fr])

def changeSlot (h : Cursor) (x : Option (Slot a)) : Write a :=
  x.map fun u => (.empty,u,h)

def write (id : ℕ) (v : Slot a) (xs : List (Slot a)) (h : Cursor) : Write a :=
  match id,v,xs with
  | 17,.custom .tape,[layer] => (stageKey layer).bind fun i => pointDraw c i h
  | 21,.custom .tape,[.word tag,x] => bind c h (fieldFrame (Fin.ofNat 256 tag) (elements x))
  | 23,.custom .tape,[.word 7,.word n] =>
    if n = (P a c.top).d then drawHead c h (P a c.top).d c.head else none
  | 23,.custom .tape,[.word 11,.word 1] => scalarDraw c h
  | 30,.custom .tape,[.word tag,.custom (.digest r)] =>
    bind c h ⟨(Fin.ofNat 256 tag),List.ofFn r⟩
  | 32,.custom .tape,[layer] => (stageKey layer).bind fun i => indexDraw c i h
  | 38,.custom .tape,[b] => batchDraw c h b
  | 39,r,[b,code,β] => changeSlot h (add r b code β)
  | 48,r,[.word n,g] => changeSlot h (fold r n g)
  | 51,range,[cap] =>
    match range.field 0,range.field 1 with
    | .word 0,.word n => (lanes n cap).map fun b => (.flag b,range,h)
    | _,_ => none
  | _,_,_ => none

def engine : Engine a where
  global i := if i = 0 then .word 6 else .empty
  read := read c.api c.top
  modify := write c

def config (a : Setup) (api : Backend) (f : Feed) (role : Bool) : Config a :=
  if role then
    ⟨api,f,2,(rotateSource liveRoots a).head,(rotateSource liveRoots a).coin⟩
  else
    ⟨api,f,0,(switchSource liveRoots a).head,(switchSource liveRoots a).coin⟩

/-- The local execution predicate uses the actual Rust inputs, all
extracted top-level blocks and the fixed primitive dispatcher. -/
def runs (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail) (arg : Rust.Public)
    (pf : Rust.Proof) (t : Cursor) :=
  accepts (engine (config a api f arg.role)).vm 0
    ((load arg pf (inputs api rest arg)).init (initial api rest arg)) t

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
