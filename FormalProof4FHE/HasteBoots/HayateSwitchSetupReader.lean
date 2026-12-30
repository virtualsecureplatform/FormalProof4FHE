module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupWord

@[expose] public section
/-! Immutable-file semantics with exact reads and a one-byte probe, including read and validation failures. -/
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


def exactRead (m : Mem) (p dst : ℕ) (x : Bytes) (size : ℕ) : Answer :=
  if size ≤ x.length then
    some (ok .absent,(m.write p (file (x.drop size))).write dst (bytes (x.take size)))
  else some (error,m)

def probe (m : Mem) (p dst : ℕ) : Bytes → Answer
  | [] => some (ok (.word 0),m)
  | b::xs => some (ok (.word 1),(m.write p (file xs)).write dst (.vector 1 (fun _ => .word b.val)))

def checkCall : Calls Data Unit := fun id args m =>
  match id,args with
  | 44,[.word 0,.word n] => some (.custom (.allocated n),m)
  | 45,[v] | 17,[v] | 34,[v] | 49,[v] => some (v,m)
  | 46,[.ptr p,.ptr dst] => do
    let .custom (.file x) := m.slots p | none
    let .custom (.allocated n) := m.slots dst | none
    exactRead m p dst x n
  | 47,[_] => some (error,m)
  | 48,[.ptr p,.ptr dst] => do
    let .custom (.file x) := m.slots p | none
    let .vector 1 _ := m.slots dst | none
    probe m p dst x
  | 50,[.data 21 _,_] => some (.empty,m)
  | 19,[.custom (.bytes x),.word 8] => some (chunks (pieces x),m)
  | 51,[.ptr p,cap] => do
    let .custom (.chunks ys) := m.slots p | none
    (anyBad cap ys).map (fun b => (.flag b,m))
  | _,_ => none

def checkVM : Machine Data Unit := ⟨globals,checkCall⟩

def checked (x : Bytes) (n : ℕ) :=
  Code.evaluate checkVM Code.checkFile 24 [file x,.word n]

abbrev Path := Code.Path checkVM Code.checkFile

def start (x : Bytes) (n : ℕ) : Frame := ⟨0,[(1,file x),(2,.word n)],()⟩

def readyProbe (x y : Bytes) : Frame := ⟨13,[(1,file y),(3,bytes x)],()⟩

theorem probe_path (x : Bytes) (n : ℕ) (fit : n*8 < 2^64) (le : n*8 ≤ x.length) :
    Path (start x n) 6 (readyProbe (x.take (n*8)) (x.drop (n*8))) := by
  let e : Frame := ⟨8,[(1,file (x.drop (n*8))),(3,bytes (x.take (n*8))),(7,ok .absent)],()⟩
  have read : Path (start x n) 3 e := by
    intro b
    let m := (start x n).before checkVM Code.checkFile b 2
    change Code.Entry.has _ (Code.resume 7 8 (exactRead m 1 3 x ((n*8)%2^64)))
    rw [Nat.mod_eq_of_lt fit,exactRead,ite_eq_left le]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact read.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩


abbrev Returns (e : Frame) (steps : ℕ) (v : V) :=
  Code.Total checkVM Code.checkFile e steps (fun y _ => y = v)

theorem from_path {x : Bytes} {e : Frame} {i j : ℕ} {v : V}
    (path : Path (start x n) i e) (ret : Returns e j v) (le : i+j ≤ 24) :
    checked x n = some v := by
  have init : (start x n).has (.atBlock 0 (Code.args [file x,.word n] ())) := ⟨rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨y,s,done,rfl⟩ := (ret.after path le).use init
  rw [checked,Code.evaluate,Code.eval_iff.mpr (show Code.invoke checkVM Code.checkFile 24
      [file x,.word n] () = .returned y s from done)]
  rfl

theorem too_short (x : Bytes) (n : ℕ) (fit : n*8 < 2^64) (lt : x.length < n*8) :
    checked x n = some error := by
  let e : Frame := ⟨8,[(7,error)],()⟩
  have fail : Path (start x n) 3 e := by
    intro b
    let m := (start x n).before checkVM Code.checkFile b 2
    change Code.Entry.has _ (Code.resume 7 8 (exactRead m 1 3 x ((n*8)%2^64)))
    rw [Nat.mod_eq_of_lt fit,exactRead,ite_eq_right (Nat.not_le.mpr lt)]
    exact ⟨rfl,rfl,rfl,trivial⟩
  exact from_path fail (j := 8) (Code.Total.returned (v := error) (s := ()) (fun _ => rfl) rfl)
    (by decide)

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
