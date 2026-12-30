module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightPack

@[expose] public section
/-! The extracted buffer factory, array initializer and mutable call wrapper. -/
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


abbrev Buffers := Fin 8 → Bytes

def buffers (buf : Buffers) : V := .custom (.buffers buf)

def allocate (cap : V) (i : ℕ) : Option Bytes := do
  let vm : Machine Data Unit :=
    ⟨globals,fun id vs m =>
      match id,vs with
      | 80,[.word 12352] => some (bytes [],m)
      | _,_ => none⟩
  let .custom (.bytes buf) ← Code.evaluate vm Code.weightBuffer 2
    [cap,.pair (.word i) .empty] | none
  pure buf

def init (cap arg : V) := Code.evaluate (Code.plain fun id vs =>
    match id,vs with
    | 57,[factory] => do
      let bs ← (List.range 8).mapM (allocate factory)
      some (buffers (fun i => bs[i.val]?.getD []))
    | _,_ => none)
  Code.weightInit 2 [cap,arg]

def initMut (cap : V) :=
  Code.evaluate (Code.plain fun id vs =>
    match id,vs with
    | 46,[v,arg] => init v arg
    | _,_ => none)
  Code.weightInitMut 2 [cap,.absent]

theorem init_eq (cap : V) : initMut cap = some (buffers (fun _ => [])) := by
  change (some (buffers fun i => (List.replicate 8 ([] : Bytes))[i.val]?.getD [])) = _
  congr 2
  funext i
  fin_cases i <;> rfl

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
