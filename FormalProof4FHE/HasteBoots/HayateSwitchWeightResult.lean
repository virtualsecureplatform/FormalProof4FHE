module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightRemainder

@[expose] public section
/-! Both preparation modes, including the original immutable slice and all recorded inputs. -/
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

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)
variable (H : Hash) (xs : Values)

def cost := 5+1+6+5*(allDigests H xs).length+6+7*(rest xs).length+5

def computeWith (u : Machine Data Log) :=
  Code.eval u Code.weightDigest (cost H xs) [elems xs] []

def compute := computeWith H xs (vm H)

def queries := Wire.blocks (xs.map Serialize.lift) ++ [Wire.vector H (xs.map Serialize.lift)]

theorem compute_eq :
    compute H xs = some (digest (H (Wire.vector H (xs.map Serialize.lift))),queries H xs) := by
  have init : (entry xs).has (.atBlock 0 (Code.args [elems xs] [])) := ⟨rfl,rfl,rfl,trivial⟩
  obtain ⟨b,eq⟩ := Code.Entry.restart init
  obtain ⟨c,last⟩ := Code.Entry.restart (all_path H xs b)
  unfold compute computeWith cost Code.eval Code.invoke
  rw [eq,Machine.run_add,last]
  rfl

def binding (mode : Mode) : V :=
  .data (match mode with | .direct => 0 | .chunked => 1) (fun _ => .empty)

def prepareVMWith (u : Machine Data Log) : Machine Data Log :=
  ⟨globals,fun id vs m =>
    match id,vs with
    | 3,[.custom (.elements ys)] => record m (computeWith H ys u)
    | _,_ => none⟩

def prepareVM := prepareVMWith H (vm H)

def read (v : V) : Option Prepared := do
  let .custom (.elements ys) := v.field 0 | none
  match v.field 1 with
  | .data 0 _ => some ⟨ys,none⟩
  | .data 1 get => do
    let .custom (.digest d) := get 0 | none
    some ⟨ys,some d⟩
  | _ => none

def events : Mode → Log
  | .direct => []
  | .chunked => queries H xs

def executeWith (u : Machine Data Log) (mode : Mode) : Option (Prepared × Log) := do
  let (v,log) ← Code.eval (prepareVMWith H u) Code.weightPrepare 4 [binding mode,elems xs] []
  let obj ← read v
  pure (obj,log)

def execute := executeWith H xs (vm H)

/-- Carry the same eight-way hash service through preparation, the
parallel iterator and the mutable batch callback. -/
def executeApi (api : Backend) (ys : Values) :=
  executeWith api.hash ys (vmWith api.hash (Batch.via api))

theorem executeApi_eq (api : Backend) (ys : Values) :
    executeApi api ys = execute api.hash ys := by
  rw [executeApi,Batch.via_eq]
  rfl

attribute [local irreducible] computeWith

theorem execute_eq (mode : Mode) :
    execute H xs mode = some ({Wire.prepare H mode (xs.map Serialize.lift) with values := xs},events H xs mode) := by
  cases mode with
  | direct => rfl
  | chunked =>
    let vs := [binding .chunked,elems xs]
    let m := Code.before (prepareVM H) Code.weightPrepare 1 vs []
    have step : Code.invoke (prepareVM H) Code.weightPrepare 2 vs [] =
        Code.resume 5 6 (record m (compute H xs)) := rfl
    unfold prepareVM at step
    unfold execute executeWith Code.eval
    rw [Code.invoke_add _ _ 2 2,step,compute_eq]
    rfl

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
