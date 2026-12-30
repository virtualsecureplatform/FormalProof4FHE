module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainSchedule

@[expose] public section
/-! Run both default WHIR wrappers and project the observed root from the successful result. The two auxiliary interfaces are instantiated by the cache and check proofs. -/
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

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok)
variable (table : Lookup) (verify : Checked) (i : Fin 6)


def first (args : List V) := Code.evaluate (scheduleVM table verify) Code.whirFirst 123 args

theorem first_eq (h : Cached table) (v : Verified verify) :
    (first table verify (args (stage i).K.log2 (stage i).rate)).bind result =
      some (liveRoots i) := by
  have path := (read_path table verify i h).trans (checked_path table verify i v)
  have done := (schedule table verify i).after path (m := 102) le_rfl
  obtain ⟨y,u,ret,out⟩ := done.use (before_root table verify i)
  rw [first,Code.evaluate,Code.eval,Code.invoke_add _ _ 21 102,ret]
  exact out

def nextVM : Machine Data Unit :=
  ⟨globals,fun id xs m => if id = 138 then (first table verify xs).map (·,m) else none⟩

def middle (xs : List V) := Code.evaluate (nextVM table verify) Code.whirSchedule 2 xs

def outerVM : Machine Data Unit :=
  ⟨globals,fun id xs m => if id = 130 then (middle table verify xs).map (·,m) else none⟩

def constructor (num rate : ℕ) :=
  Code.evaluate (outerVM table verify) Code.whirNew 2 [.word num,.word rate,.word 1]

theorem middle_eq (num rate : ℕ) :
    middle table verify [.word num,.word rate,.word 1,.word 5,.word 4] =
      first table verify (args num rate) := by
  let xs : List V := [.word num,.word rate,.word 1,.word 5,.word 4]
  let vm := nextVM table verify
  let m := Code.before vm Code.whirSchedule 0 xs ()
  have step : Code.invoke vm Code.whirSchedule 1 xs () =
      Code.resume 0 2 ((first table verify (args num rate)).map (·,m)) := rfl
  rw [middle,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,step]
  cases first table verify (args num rate) <;> rfl

theorem constructor_eq (num rate : ℕ) :
    constructor table verify num rate = first table verify (args num rate) := by
  let xs : List V := [.word num,.word rate,.word 1]
  let vm := outerVM table verify
  let m := Code.before vm Code.whirNew 0 xs ()
  have step : Code.invoke vm Code.whirNew 1 xs () =
      Code.resume 0 2
        ((middle table verify [.word num,.word rate,.word 1,.word 5,.word 4]).map (·,m)) := rfl
  rw [constructor,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,step,middle_eq]
  cases first table verify (args num rate) <;> rfl

def build (num rate : ℕ) : Option Goldilocks := (constructor fetch check num rate).bind result

theorem build_eq :
    build (stage i).K.log2 (stage i).rate = some (liveRoots i) := by
  rw [build,constructor_eq]
  exact first_eq _ _ _ fetched verified

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
