module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseStart

@[expose] public section
/-! Normal returns of sparse::authenticate. A false return is
separate from a machine stop. Accepted traces include precisely the
messages recorded by the byte-level multiproof verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


def Request.fuel (a : Request) := 16 + (10 + cost a.ids.length a.d)

def Request.result (a : Request) (api : Backend) :=
  api.authenticate a.width a.root a.d a.ids (a.xs.map Serialize.word) a.aux

def verify (fn : Hashing) (a : Request) : Option (Option (List Input)) := do
  let (.flag accepted,t) ← Code.eval (vm fn) Code.sparse a.fuel a.args [] | none
  return if accepted then some t else none

variable {a : Request} {fn : Hashing} {api : Backend}

theorem total (ok : Shape a) (groups : grouped fn api)
    (leaves : a.width * a.ids.length = a.xs.length → LeafResult fn api a) :
    Code.Total (vm fn) Code.sparse (a.pre 0) a.fuel (outcome (a.result api)) := by
  have path := guards fn ok
  rw [Request.result,Backend.authenticate,List.length_map]
  by_cases size : a.width * a.ids.length = a.xs.length
  · rw [ite_eq_left size] at path ⊢
    exact (from_leaves ok groups (leaves size)).after path le_rfl
  · rw [ite_eq_right size] at path ⊢
    exact (bad_length fn a).after path (by unfold Request.fuel; omega)

theorem normal (ok : Shape a) (groups : grouped fn api)
    (leaves : a.width * a.ids.length = a.xs.length → LeafResult fn api a) :
    ∃ v s, Code.invoke (vm fn) Code.sparse a.fuel a.args [] = .returned v s ∧
      outcome (a.result api) v s :=
  (total ok groups leaves).use (o := .atBlock 0 (Code.args a.args []))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem verify_eq (ok : Shape a) (groups : grouped fn api)
    (leaves : a.width * a.ids.length = a.xs.length → LeafResult fn api a) :
    verify fn a = some (a.result api) := by
  obtain ⟨v,s,run,post⟩ := normal ok groups leaves
  unfold verify Code.eval
  rw [run]
  cases h : a.result api with
  | none =>
    rw [h,outcome] at post
    rw [post]
    rfl
  | some xs =>
    rw [h,outcome] at post
    rw [post.1,post.2]
    rfl

theorem accepts_iff (ok : Shape a) (groups : grouped fn api)
    (leaves : a.width * a.ids.length = a.xs.length → LeafResult fn api a) (t : List Input) :
    (vm fn).reaches Code.sparse (.atBlock 0 (Code.args a.args [])) (.flag true) t ↔
      a.result api = some t := by
  obtain ⟨v,s,run,post⟩ := normal ok groups leaves
  unfold Code.invoke at run
  rw [Machine.advance _ a.fuel,run,Machine.returned_iff]
  cases h : a.result api with
  | none =>
    rw [h,outcome] at post
    simp [post]
  | some xs =>
    rw [h,outcome] at post
    simp [post.1,post.2]

def backend (api : Backend) : Hashing where
  leaves ids xs width :=
    let log := leafInputs (unpack width ids (xs.map Serialize.word)) ids
    some (api.groups log,log)
  groups us := some (api.groups us,us)

theorem backend_eq (api : Backend) (ok : Shape a) :
    verify (backend api) a = some (a.result api) :=
  verify_eq ok (fun _ _ => rfl) (fun _ => rfl)

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
