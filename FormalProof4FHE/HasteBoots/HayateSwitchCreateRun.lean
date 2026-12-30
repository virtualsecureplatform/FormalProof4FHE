module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateSound

@[expose] public section
/-! The file constructor opens a fresh output, computes the combined word count and returns the sampler result. -/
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

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)
variable (cap : V) (t : Supply) (x : Bytes) (n : ℕ)
variable (fuel : ℕ)

def initialState : IOState := ⟨t,[],false⟩

def sample (state : IOState) :=
  Code.eval sampleVM Code.sampleSetup (1+fuel) [cap,writer,.word n] state

def createCall : Calls Data IOState := fun id args m =>
  match id,args with
  | 7,[.custom (.path _)] => some (ok writer,m)
  | 8,[v] => some (v,m)
  | 9,[.custom (.file [])] => some (writer,m)
  | 1,[.flag role] => (Material.count role).map fun i => (.word i,m)
  | 11,[.data 0 _,.custom (.file []),.word count] =>
    -- The freshly created closure captures no fields.
    (sample .absent count fuel m.state).map fun (v,s) => (v,{m with state := s})
  | _,_ => none

def createVM : Machine Data IOState := ⟨globals,createCall fuel⟩

def create := Code.eval (createVM fuel) Code.createSetup 9
  [.custom (.path [])] (initialState t)

theorem create_eq : create t fuel = sample .absent Parameters.total fuel (initialState t) := by
  let args : List V := [.custom (.path [])]
  let m := Code.before (createVM fuel) Code.createSetup 7 args (initialState t)
  have step : Code.invoke (createVM fuel) Code.createSetup 8 args (initialState t) =
      Code.resume 0 20 ((sample .absent Parameters.total fuel (initialState t)).map
        fun (v,s) => (v,{m with state := s})) := rfl
  rw [create,Code.eval,Code.invoke_add _ _ 8 1,step]
  cases sample .absent Parameters.total fuel (initialState t) <;> rfl

theorem sample_sound {v : V} {s : IOState} (fit : n ≤ 2^64)
    (h : sample cap n fuel (initialState t) = some (v,s)) : Exact t [] n v s := by
  obtain ⟨b,eq⟩ := Code.Entry.restart (initial cap t n)
  rw [sample,Code.eval_iff,Code.invoke_add] at h
  rw [initialState,eq] at h
  exact sound cap t [] n fit b fuel v s h

theorem sample_complete (f : ℕ) (ys : List Goldilocks)
    (pre : ys <+: accepted t f) (len : ys.length = n) (fit : n ≤ 2^64) :
    ∃ k u, sample cap n k (initialState t) =
      some (ok .absent,⟨u,ys.flatMap limb,true⟩) := by
  obtain ⟨b,eq⟩ := Code.Entry.restart (initial cap t n)
  obtain ⟨u,k,h⟩ := completes cap t [] n f ys pre len fit b
  refine ⟨k,u,?_⟩
  rw [sample,Code.eval_iff,Code.invoke_add,initialState,eq]
  exact h

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
