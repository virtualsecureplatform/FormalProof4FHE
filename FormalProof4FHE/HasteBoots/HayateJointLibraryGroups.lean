module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryGroup

@[expose] public section
/-! All entries of the indexed parallel zip. On success record
every worker's hash calls in increasing group order. Equality of the
base and directory lengths is supplied by the extracted preflight. -/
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

def collectTraces {k : ℕ} (traces : Fin k → Trace) : Trace :=
  if ∀ g, (traces g).isSome then
    some (List.ofFn (fun g => (traces g).getD [])).flatten
  else none

def parallel (api : Backend) (pairs layer ids : Slot a) : Trace :=
  match pairs with
  | .vector count get => collectTraces (fun g : Fin count => trace api layer ids (get g))
  | _ => none

def pairAt (l : Layout n) (u : Vectors.Authentication) (g : ℕ) : Slot a :=
  .pair ((groups l).get g) ((base u).get g)

theorem pairs (eq : u.base.val.length = c.layout.groups) :
    (load a role rest api c u).pairs = .vector c.layout.groups (pairAt c.layout u) := by
  change Cell.vector (min c.layout.groups u.base.val.length) _ = _
  rw [eq,min_self]
  rfl

theorem item (g : Fin c.layout.groups) :
    pairAt (a := a) c.layout u g = .pair (group c.layout g)
      (.custom (.opening (Vectors.base c u g))) := by
  rw [pairAt,groups]
  dsimp only
  rw [dite_eq_left g.isLt]
  rfl

theorem parallel_eq (ids : (P a j).Draws) (eq : u.base.val.length = c.layout.groups) :
    parallel api (load a role rest api c u).pairs (stageAt a j).cell (.custom (.index j ids)) =
      c.layout.authenticate (i := j) api (Vectors.base c u) ids := by
  rw [pairs eq]
  change collectTraces (fun g : Fin c.layout.groups =>
    trace api (stageAt a j).cell (.custom (.index j ids)) (pairAt c.layout u g)) =
    collectTraces (c.layout.inspect (i := j) api (Vectors.base c u) ids)
  congr 1
  funext g
  rw [item,trace_eq]
  rfl

def record (s : Cursor) (xs : Trace) : Model.Read a :=
  match xs with
  | none => some (.flag false,s)
  | some keys => some (.flag true,s.record keys)

theorem record_eq (s : Cursor) (keys : List Bytes) :
    record (a := a) s (some keys) = some (.flag true,s.record keys) := rfl

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
