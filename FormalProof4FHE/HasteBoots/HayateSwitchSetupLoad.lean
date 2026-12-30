module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupBuild
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupCheck

@[expose] public section
/-! Run load with an independently supplied immutable file. The debug constructor is not a supported call. -/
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

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open NativeTranscript (utf8)
open Parameters (limb)
variable (H : Bytes → Digest)
variable (role : Bool) (x : Bytes)

def viaClosure (p : ℕ) (m : Mem) : Answer := do
  let .ptr src := (m.slots p).field 0 | none
  let .custom (.chunks ys) := m.slots src | none
  let (obj,s) ← build H role ys
  pure (.custom (.installed obj),m.write src (chunks s))

def loadCall : Calls Data Unit := fun id args m =>
  match id,args with
  | 1,[.flag r] => (count r).map fun n => (.word n,m)
  | 13,[.custom (.path y)] => some (ok (file y),m)
  | 8,[v] | 16,[v] | 17,[v] => some (v,m)
  | 14,[_] => some (error,m)
  | 15,[.custom (.file y),.word n] => (checked y n).map (·,m)
  | 18,[.custom (.bytes y),.word i] =>
    if i ≤ y.length then some (.pair (bytes (y.take i)) (bytes (y.drop i)),m) else none
  | 19,[.custom (.bytes y),.word 8] => some (chunks (pieces y),m)
  | 20,[.flag r,.ptr p] => viaClosure H r p m
  | 21,[.ptr p] =>
    match m.slots p with
    | .custom (.chunks []) => some (.absent,m)
    | .custom (.chunks (y::ys)) => some (.present (bytes y),m.write p (chunks ys))
    | _ => none
  | 22,[.data tag _] => some (.flag (tag == 0),m)
  | _,_ => none

def loadVM : Machine Data Unit := ⟨globals,loadCall H⟩

def provided : List V := [.flag role,.present (.custom (.path x))]

/-- A normal return distinguishes a loaded setup and an I/O error.
The outer option separately detects an unsupported or stopped run. -/
def result : V → Option (Option Installed)
  | .data 0 f => do
    let .custom (.installed obj) := f 0 | none
    some (some obj)
  | .data 1 _ => some none
  | _ => none

def load : Option (Option Installed) := do
  let v ← Code.evaluate (loadVM H) Code.loadSetup 22 (provided role x)
  result v

def validated (v : V) : Frame :=
  ⟨19,[(1,.flag role),(7,.word (wordCount false)),(10,v),(12,ok (file x))],()⟩

theorem validate_path :
    (validated role x (if valid x Parameters.total then ok (bytes x) else error)).has
      (Code.invoke (loadVM H) Code.loadSetup 7 (provided role x) ()) := by
  let m := Code.before (loadVM H) Code.loadSetup 6 (provided role x) ()
  have step : Code.invoke (loadVM H) Code.loadSetup 7 (provided role x) () =
      Code.resume 10 19 ((checked x Parameters.total).map (·,m)) := rfl
  rw [step,checked_eq _ total_fits]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def complete (obj : Option Installed) (v : V) (_ : Unit) := result v = some obj

theorem load_done (v : V) (obj : Option Installed)
    (p : (validated role x v).has (Code.invoke (loadVM H) Code.loadSetup 7 (provided role x) ()))
    (t : Code.Total (loadVM H) Code.loadSetup (validated role x v) 15 (complete obj)) :
    load H role x = some obj := by
  obtain ⟨y,s,done,h⟩ := t.use p
  rw [load,Code.evaluate,Code.eval,Code.invoke_add _ _ 7 15,done]
  exact h

theorem invalid (bad : ¬ valid x Parameters.total) : load H role x = some none := by
  have path := validate_path H role x
  rw [ite_eq_right bad] at path
  refine load_done H role x error none path ?_
  intro b
  exact ⟨_,_,rfl,rfl⟩

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
