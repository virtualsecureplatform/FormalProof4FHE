module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseSchedule
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameRead

@[expose] public section
/-! Execute the opening wrapper in both formats. The callee receives
the column depth and the width in raw words. Its successful record is
passed on unchanged. -/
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

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


def checkOpening (api : Backend) (op : Sparse) (r : Digest) (depth : ℕ)
    (ids : List ℕ) (w : ℕ) (s : Cursor) : Read a := do
  let trace ← Merkle.verify (Merkle.backend api) (sparseRequest op r depth ids w)
  return match trace with
  | none => (.flag false,s)
  | some keys => (.flag true,s.record keys)

def openingMachine (api : Backend) : Machine (Atom a) Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 22,[.word u] => some (.word u.log2,m)
    | 97,[.custom (.opening op),.custom (.digest r),.word depth,.custom (.index _j ids),.word w] =>
      (checkOpening (a := a) api op r depth (Wire.positions ids) w m.state).map
        fun ans => (ans.1,{m with state := ans.2})
    | _,_ => none⟩

def authenticate (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (r : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) : Read a :=
  Code.eval (openingMachine api) Code.authenticate 5
    [.custom (.opening op),(stageAt a j).cell,digest r,.custom (.index j ids),.flag base] s

theorem auth_eq (api : Backend) (a : Setup) (j : Fin 6) (op : Sparse) (r : Digest)
    (ids : (P a j).Draws) (base : Bool) (s : Cursor) :
    authenticate api a j op r ids base s = some (Model.auth api a j op r ids base s) := by
  have step : authenticate api a j op r ids base s =
      checkOpening api op r (P a j).n.log2 (Wire.positions ids)
        ((2^(P a j).d * (if base then 1 else 6)) % 2^64) s := by
    let args : List (Slot a) :=
      [.custom (.opening op),(stageAt a j).cell,digest r,.custom (.index j ids),.flag base]
    let m := Code.before (openingMachine api) Code.authenticate 3 args s
    let reply := checkOpening (a := a) api op r (P a j).n.log2 (Wire.positions ids)
      ((2^(P a j).d * (if base then 1 else 6)) % 2^64) s
    have call : Code.invoke (openingMachine api) Code.authenticate 4 args s =
        Code.resume 0 7 (reply.map fun ans => (ans.1,{m with state := ans.2})) := by
      cases base <;> rfl
    change Code.eval (openingMachine api) Code.authenticate (4+1) args s = reply
    unfold Code.eval
    rw [Code.invoke_add,call]
    cases reply <;> rfl
  rw [step,← fmt_width,Nat.mod_eq_of_lt (format_size a j base).2.1]
  rw [checkOpening,Merkle.backend_eq api (schedule_shape op r ids base)]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
