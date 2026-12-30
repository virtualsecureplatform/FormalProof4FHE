module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupPieces

@[expose] public section
/-! Release file cells and the checked setup word predicate. Every invoked slice is exactly eight bytes. -/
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
open TranscriptFrame (fromLittleEndian)

structure PlanData where
  k : ℕ
  n : ℕ
  root : Goldilocks
  width : ℕ
  weights : List Goldilocks

structure StageData where
  plan : PlanData
  rows : ℕ
  samples : ℕ
  draws : ℕ

structure Installed where
  stages : List StageData
  tag : Digest

inductive Data where
  | bytes (x : Bytes)
  | file (x : Bytes)
  | path (x : Bytes)
  | allocated (n : ℕ)
  | chunks (ys : List Bytes)
  | base (x : Goldilocks)
  | installed (obj : Installed)
  | profile (xs : List Geometry)
  | stages (xs : List StageData)
  | windows (xs : List StageData)
  | fields (xs : List Goldilocks)
  | batches (xs : List (List Goldilocks))
  | counts (xs : List ℕ)
  | hash (buf : Bytes)
  | digest (tag : Digest)

abbrev V := Cell Data
abbrev Mem := Locals Data Unit
abbrev Frame := Code.Entry Data Unit
abbrev Answer := Option (V × Mem)

def bytes (x : Bytes) : V := .custom (.bytes x)
def file (x : Bytes) : V := .custom (.file x)
def chunks (xs : List Bytes) : V := .custom (.chunks xs)
def ok (v : V) : V := .data 0 (fun i => if i = 0 then v else .empty)
def error : V := .present .empty

def globals (i : ℕ) : V := if i = 2 then .word goldilocksModulus else .empty

def wordCall : ℕ → List V → Option V
  | 36,[.custom (.bytes x)] => some (if x.length = 8 then ok (bytes x) else error)
  | 37,[.data 0 get] => some (get 0)
  | 38,[.custom (.bytes x)] => some (.word (fromLittleEndian x))
  | _,_ => none

def wordVM : Machine Data Unit := ⟨globals,fun id xs m => (wordCall id xs).map (·,m)⟩

def checkWord (cap : V) (x : Bytes) :=
  Code.evaluate wordVM Code.invalidWord 4 [cap,.pair (bytes x) .empty]

theorem checkWord_eq (cap : V) (x : Bytes) (len : x.length = 8) :
    checkWord cap x = some (.flag (bad x)) := by
  let vs := [cap,.pair (bytes x) .empty]
  let m := Code.before wordVM Code.invalidWord 0 vs ()
  have step : Code.invoke wordVM Code.invalidWord 1 vs () =
      Code.resume 6 2 (some ((if x.length = 8 then ok (bytes x) else error),m)) := rfl
  rw [checkWord,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 3,step,ite_eq_left len]
  rfl

def anyBad (cap : V) : List Bytes → Option Bool
  | [] => some false
  | y::ys => do
    let .flag b ← checkWord cap y | none
    if b then some true else anyBad cap ys

theorem anyBad_eq (cap : V) (x : Bytes) :
    anyBad cap (pieces x) = some ((pieces x).any bad) := by
  have aux (ys : List Bytes) (h : ∀ y ∈ ys, y.length = 8) :
      anyBad cap ys = some (ys.any bad) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [anyBad,checkWord_eq _ _ (h _ (List.mem_cons_self ..)),
        ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),List.any_cons]
      cases bad y <;> rfl
  exact aux _ (piece_size x)

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
